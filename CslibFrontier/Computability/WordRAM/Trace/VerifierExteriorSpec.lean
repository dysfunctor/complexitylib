/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagram
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordWords

/-!
# Padding word families and choosing free input and output sites
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.VerifierDiagram

open LinkerWords

section Padding

variable {A B X : Type*}

/-- Extend a family indexed by `B` along an embedding into `A`, giving every index outside
the image the fixed value `w0`. -/
noncomputable def padFamily (e : B ↪ A) (word : B → X) (w0 : X) : A → X :=
  Function.extend e word fun _ => w0

@[simp]
theorem padFamily_apply_embedding (e : B ↪ A) (word : B → X) (w0 : X) (b : B) :
    padFamily e word w0 (e b) = word b :=
  e.injective.extend_apply _ _ b

variable [Fintype A] [Fintype B] {P : Type*} [Fintype P] {n : ℕ}

end Padding

/-- The boundary cells of a verifier with `a` inputs and `o` outputs. Each cell is either a
free exterior site (`none`) or pinned to a fixed literal (`some b`). -/
structure ExteriorSpec (a o : ℕ) where
  /-- The treatment of each input boundary cell. -/
  input : Fin a → Option Bool
  /-- The treatment of each output boundary cell. -/
  output : Fin o → Option Bool

namespace ExteriorSpec

variable {a o p n : ℕ} (spec : ExteriorSpec a o)

/-- The free input cells. -/
abbrev FreeInput := {i : Fin a // spec.input i = none}

/-- The free output cells. -/
abbrev FreeOutput := {j : Fin o // spec.output j = none}

/-- The cell-level pins of a spec placed at the given input and output cells. -/
noncomputable def pin (inCell : Fin a → Slot p n) (outCell : Fin o → Slot p n) :
    Slot p n → Option Bool :=
  Function.extend inCell spec.input (Function.extend outCell spec.output fun _ => none)

theorem pin_input {inCell : Fin a → Slot p n} (outCell : Fin o → Slot p n)
    (hin : Function.Injective inCell) (i : Fin a) :
    spec.pin inCell outCell (inCell i) = spec.input i :=
  hin.extend_apply _ _ i

theorem pin_output {inCell : Fin a → Slot p n} {outCell : Fin o → Slot p n}
    (hout : Function.Injective outCell) (hdisj : ∀ i j, inCell i ≠ outCell j) (j : Fin o) :
    spec.pin inCell outCell (outCell j) = spec.output j := by
  rw [pin, Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hdisj i j hi]
  exact hout.extend_apply _ _ j

theorem pin_of_not_mem {inCell : Fin a → Slot p n} {outCell : Fin o → Slot p n} (s : Slot p n)
    (hin : s ∉ Set.range inCell) (hout : s ∉ Set.range outCell) :
    spec.pin inCell outCell s = none := by
  rw [pin, Function.extend_apply' _ _ _ hin, Function.extend_apply' _ _ _ hout]

/-- The exterior sites: `m` terminal cells followed by the free input and output cells. -/
abbrev Site (m : ℕ) := Fin m ⊕ spec.FreeInput ⊕ spec.FreeOutput

/-- Place the exterior sites at pairwise distinct cells. -/
@[expose] def sites {m : ℕ} (terminal : Fin m ↪ Slot p n) (inCell : Fin a ↪ Slot p n)
    (outCell : Fin o ↪ Slot p n) (hti : ∀ w i, terminal w ≠ inCell i)
    (hto : ∀ w j, terminal w ≠ outCell j) (hio : ∀ i j, inCell i ≠ outCell j) :
    spec.Site m ↪ Slot p n where
  toFun := Sum.elim terminal (Sum.elim (fun i => inCell i.val) (fun j => outCell j.val))
  inj' := by
    rintro (w | i | j) (w' | i' | j') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (terminal.injective h)
    · exact (hti w i' h).elim
    · exact (hto w j' h).elim
    · exact (hti w' i h.symm).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext (inCell.injective h))
    · exact (hio i j' h).elim
    · exact (hto w' j h.symm).elim
    · exact (hio i' j h.symm).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (outCell.injective h))

section Sites

variable {m : ℕ} (terminal : Fin m ↪ Slot p n) (inCell : Fin a ↪ Slot p n)
  (outCell : Fin o ↪ Slot p n) (hti : ∀ w i, terminal w ≠ inCell i)
  (hto : ∀ w j, terminal w ≠ outCell j) (hio : ∀ i j, inCell i ≠ outCell j)

theorem sites_terminal (w : Fin m) :
    spec.sites terminal inCell outCell hti hto hio (.inl w) = terminal w := rfl

theorem sites_input (i : spec.FreeInput) :
    spec.sites terminal inCell outCell hti hto hio (.inr (.inl i)) = inCell i.val := rfl

theorem sites_output (j : spec.FreeOutput) :
    spec.sites terminal inCell outCell hti hto hio (.inr (.inr j)) = outCell j.val := rfl

end Sites

end ExteriorSpec

end Cslib.WordRAM.RegisterTrace.Compiler.VerifierDiagram

end
