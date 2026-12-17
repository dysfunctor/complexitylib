/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeExteriorLiteralTape
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordWords
import all CslibFrontier.Computability.WordRAM.Trace.LinkerWords
import all CslibFrontier.Computability.WordRAM.Trace.NativeExteriorLiteralTape
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedWiring

/-!
# Generic pieces of the verifier diagram

The verifier diagram supplies its exterior literals in two stages. First some cells of a
template diagram are *pinned* to fixed literals (`pinnedDiagram`). Then a bit vector is
*assigned* to an embedded set of free exterior sites (`ExteriorChoices.assignedDiagram`).
Neither stage touches the links, and a linked cell always reads its link bit.

The coefficient side of the diagonal argument indexes all word families by one fixed type
`A`. A family indexed by a smaller type `B` embeds into `A` by giving every index outside the
image one fixed word (`padFamily`). When `card A - card B` is even, the padding changes
neither the signed contraction nor any coefficient count of the wiring polynomial modulo two.

* `pinnedDiagram`: override the literal template at pinned cells.
* `assignedDiagram_reindex`: the assigned diagram depends only on the image of the sites.
* `padFamily`, `padFamily_apply_embedding`: the padded family agrees with the family on the image.
* `ExteriorSpec`: pins (`some b`) and free sites (`none`) for the boundary cells of `a` inputs
  and `o` outputs.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.VerifierDiagram

open Cslib.Circuits.Arithmetic.ParseTable LinkerWords ExteriorChoices

section Pins

variable {p n links : ℕ}

/-- The diagram whose literal template is overridden by the pinned literal wherever `pin`
gives one. The links are unchanged. -/
@[expose] def pinnedDiagram (D : Diagram p n links) (pin : Slot p n → Option Bool) :
    Diagram p n links where
  endpoint := D.endpoint
  literal s := (pin s).getD (D.literal s)

@[simp]
theorem pinnedDiagram_endpoint (D : Diagram p n links) (pin : Slot p n → Option Bool) :
    (pinnedDiagram D pin).endpoint = D.endpoint := rfl

@[simp]
theorem pinnedDiagram_literal (D : Diagram p n links) (pin : Slot p n → Option Bool)
    (s : Slot p n) : (pinnedDiagram D pin).literal s = (pin s).getD (D.literal s) := rfl

/-- A linked cell reads its link bit. -/
theorem word_endpoint (D : Diagram p n links) (bits : BitString links)
    (u : Fin links × Fin 2) :
    word D bits (D.endpoint u).1 (D.endpoint u).2 = bits u.1 :=
  D.endpoint.injective.extend_apply (fun e => bits e.1) D.literal u

/-- An unlinked cell reads its literal. -/
theorem word_of_not_linked (D : Diagram p n links) (bits : BitString links) (s : Slot p n)
    (hs : s ∉ Set.range D.endpoint) : word D bits s.1 s.2 = D.literal s :=
  Function.extend_apply' _ _ _ hs

/-- An assigned site reads its assigned bit as a literal. -/
@[simp]
theorem assignedDiagram_literal_site {k : ℕ} (D : Diagram p n links) (sites : Fin k ↪ Slot p n)
    (bits : BitString k) (i : Fin k) :
    (assignedDiagram D sites bits).literal (sites i) = bits i :=
  sites.injective.extend_apply bits D.literal i

/-- A cell outside the sites keeps its template literal. -/
theorem assignedDiagram_literal_of_not_site {k : ℕ} (D : Diagram p n links)
    (sites : Fin k ↪ Slot p n) (bits : BitString k) (s : Slot p n)
    (hs : s ∉ Set.range sites) : (assignedDiagram D sites bits).literal s = D.literal s :=
  Function.extend_apply' _ _ _ hs

@[simp]
theorem assignedDiagram_endpoint {k : ℕ} (D : Diagram p n links) (sites : Fin k ↪ Slot p n)
    (bits : BitString k) : (assignedDiagram D sites bits).endpoint = D.endpoint := by
  unfold assignedDiagram
  rfl

/-- Renumbering the sites together with the assigned bits gives the same diagram. -/
theorem assignedDiagram_reindex {k k' : ℕ} (D : Diagram p n links) (sites : Fin k ↪ Slot p n)
    (σ : Fin k' ≃ Fin k) (bits : BitString k) :
    assignedDiagram D (σ.toEmbedding.trans sites) (bits ∘ σ) = assignedDiagram D sites bits := by
  have hrange : Set.range (σ.toEmbedding.trans sites) = Set.range sites := by
    ext s
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨σ i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨σ.symm i, by simp⟩
  change Diagram.mk D.endpoint _ = Diagram.mk D.endpoint _
  congr 1
  funext s
  by_cases hs : s ∈ Set.range sites
  · obtain ⟨i, rfl⟩ := hs
    have h := (σ.toEmbedding.trans sites).injective.extend_apply (bits ∘ σ) D.literal (σ.symm i)
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.apply_symm_apply,
      Function.comp_apply] at h
    rw [h, sites.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hs, Function.extend_apply' _ _ _ fun h => hs (hrange ▸ h)]

/-- The two-stage word: links first, then assigned sites, then pins, then the template. -/
theorem word_assigned_pinnedDiagram {k : ℕ} (D : Diagram p n links)
    (pin : Slot p n → Option Bool) (sites : Fin k ↪ Slot p n) (τ : BitString k)
    (bits : BitString links) (s : Slot p n) (hs : s ∉ Set.range D.endpoint) :
    word (assignedDiagram (pinnedDiagram D pin) sites τ) bits s.1 s.2 =
      Function.extend sites τ (fun s => (pin s).getD (D.literal s)) s :=
  word_of_not_linked _ bits s hs

end Pins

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
