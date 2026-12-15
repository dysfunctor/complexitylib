/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeExteriorChoices
import all CslibFrontier.Computability.WordRAM.Trace.LinkerWords
import all CslibFrontier.Computability.WordRAM.Trace.NativeExteriorChoices

/-! # Consume native exterior assignments as literal inputs to a signed diagram -/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.ExteriorChoices

open Cslib.Probability BinaryChoice LinkerWords

/-- A physical diagram with its selected exterior literals supplied by one assignment. -/
noncomputable def assignedDiagram {p n k links : ℕ} (D : Diagram p n links)
    (sites : Fin k ↪ Slot p n) (bits : BitString k) : Diagram p n links where
  endpoint := D.endpoint
  literal := Function.extend sites bits D.literal

/-- The native signed linker sees the selected exterior bits at their original sites. -/
theorem assignedWord_read {p n k links : ℕ} (D : Diagram p n links)
    (sites : Fin k ↪ Slot p n) (bits : BitString k) (paired : BitString links)
    (i : Fin k) (hi : sites i ∉ Set.range D.endpoint) :
    word (assignedDiagram D sites bits) paired (sites i).1 (sites i).2 = bits i := by
  change Function.extend D.endpoint (fun e => paired e.1)
    (Function.extend sites bits D.literal) (sites i) = bits i
  rw [Function.extend_apply' _ _ _ hi, sites.injective.extend_apply]

/-- Updating the physical exterior cells supplies exactly the corresponding updated literals. -/
theorem assignedLiteralTape {p n k links : ℕ} (D : Diagram p n links)
    (sites : Fin k ↪ Slot p n) (bits : BitString k) (base : ℕ) (mem : ℕ → ℕ)
    (hlit : LiteralTape D base mem) :
    LiteralTape (assignedDiagram D sites bits) base (install sites base mem bits) := by
  intro s hs
  change install sites base mem bits (address base s) =
    (Function.extend sites bits D.literal s).toNat
  by_cases h : s ∈ Set.range sites
  · obtain ⟨i, rfl⟩ := h
    rw [install_read, sites.injective.extend_apply]
  · have hn : ¬ ∃ i, (address base ∘ sites) i = address base s := by
      rintro ⟨i, hi⟩
      exact h ⟨i, address_injective base hi⟩
    rw [install, Function.extend_apply' _ _ _ hn, Function.extend_apply' _ _ _ h]
    exact hlit s hs

/-- Exterior assignment leaves the signed link records intact. -/
theorem assignedEndpointTape {p n k links : ℕ} (D : Diagram p n links)
    (sites : Fin k ↪ Slot p n) (bits : BitString k) (src base : ℕ) (mem : ℕ → ℕ)
    (hsep : src + 4 * links ≤ base) (htape : EndpointTape D src mem) :
    EndpointTape (assignedDiagram D sites bits) src (install sites base mem bits) := by
  have hframe (j : ℕ) (hj : j < base) : install sites base mem bits j = mem j := by
    have hn : ¬∃ i, (address base ∘ sites) i = j := by
      rintro ⟨i, hz⟩
      have h := Nat.le_add_right (base + (sites i).1.val * n) (sites i).2.val
      change base + (sites i).1.val * n + (sites i).2.val = j at hz
      omega
    rw [install, Function.extend_apply' _ _ _ hn]
  constructor
  · intro u
    have hi := u.1.isLt
    have hj := u.2.isLt
    rw [hframe _ (by omega)]
    exact htape.processor u
  · intro u
    have hi := u.1.isLt
    have hj := u.2.isLt
    rw [hframe _ (by omega)]
    exact htape.slot u

/-- The native fair assignment supplies a coefficient-ready pair and literal tape
for each observed bit vector. The linker and coefficient evaluator may use the
selected vector to choose the corresponding diagram on the same physical memory. -/
theorem exec_assigned_tapes {p n k links : ℕ} (D : Diagram p n links)
    (sites : Fin k ↪ Slot p n) (W src linkSrc base : ℕ) (mem : ℕ → ℕ)
    (hsep : src + 2 * k ≤ base ∨ base + p * n ≤ src)
    (hsrc : Fits W (src + 2 * k)) (hbox : Fits W (base + p * n))
    (hin : SiteTape sites src mem)
    (hlink : linkSrc + 4 * links ≤ base)
    (htape : EndpointTape D linkSrc mem) (hlit : LiteralTape D base mem) :
    let read := fun (y : Data 9) (i : Fin k) => decide (y.mem (address base (sites i)) = 1)
    ExecRandLaw W code (initial src k base n mem)
      (fun y => EndpointTape (assignedDiagram D sites (read y)) linkSrc y.mem ∧
        LiteralTape (assignedDiagram D sites (read y)) base y.mem)
      (ticks k) k read (PMF.uniformOfFintype (BitString k)) ∧
    AtDepth k (codeComp W code (initial src k base n mem)) := by
  intro read
  obtain ⟨he, hd⟩ := exec sites W src base mem hsep hsrc hbox hin
  let observe (m : ℕ → ℕ) (i : Fin k) := decide (m (address base (sites i)) = 1)
  have hobserve : observe ∘ install sites base mem = id := by
    funext bits i
    change decide (install sites base mem bits (address base (sites i)) = 1) = bits i
    rw [install_read]
    cases bits i <;> rfl
  have h := (he.withSupport.map observe).mono
    (Q := fun y => EndpointTape (assignedDiagram D sites (read y)) linkSrc y.mem ∧
      LiteralTape (assignedDiagram D sites (read y)) base y.mem) (fun y hs => by
        have hsupport := hs.2
        rw [PMF.support_map] at hsupport
        obtain ⟨bits, _, hb⟩ := hsupport
        have hread : read y = bits := by
          change observe y.mem = bits
          rw [← hb]
          exact congrFun hobserve bits
        rw [hread, ← hb]
        exact ⟨assignedEndpointTape D sites bits linkSrc base mem hlink htape,
          assignedLiteralTape D sites bits base mem hlit⟩) (le_refl _) (le_refl _)
  refine ⟨h.congr_law ?_, hd⟩
  rw [PMF.map_comp, hobserve, PMF.map_id]

end Cslib.WordRAM.RegisterTrace.Compiler.ExteriorChoices

end
