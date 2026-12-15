/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords.Continuation
public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagram
import all CslibFrontier.Computability.WordRAM.Trace.LinkerWords
import all CslibFrontier.Computability.WordRAM.Trace.LinkerWords.Continuation

/-!
# Self-linked exterior sites in the native linker

The native linker loop `LinkerWords.code` draws one fair bit per four-word endpoint record and
writes it to both recorded cells. When a record repeats the same unlinked slot `(s, s)`, the
unchanged loop draws one fair bit and writes it to `s`.

Appending one self-link record per free exterior site after the ordinary link records lets the
unchanged 10-register linker program sample both link bits and free exterior bits in a single
pass. Every diagram plus disjoint free sites is a `FreeDiagram`, and its combined bit family
agrees pointwise with `ExteriorChoices.assignedDiagram`.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

open Cslib.Probability BinaryChoice GuessFrame

/-- A well-formed wiring diagram together with an embedded family of free exterior sites
disjoint from all linked endpoints. -/
structure FreeDiagram (p n links free : ℕ) where
  /-- The underlying linked wiring and literal template. -/
  diagram : Diagram p n links
  /-- The free exterior sites to be sampled independently by self-links. -/
  site : Fin free ↪ Slot p n
  /-- No free exterior site coincides with any linked endpoint. -/
  disjoint : ∀ i u, site i ≠ diagram.endpoint u

namespace FreeDiagram

variable {p n links free : ℕ}

/-- The ordinary links come first. Both ends of each free record point to its one site. -/
def endpointSlot (F : FreeDiagram p n links free) (u : Fin (links + free) × Fin 2) : Slot p n :=
  Fin.append (fun i => F.diagram.endpoint (i, u.2)) F.site u.1

@[simp]
theorem endpointSlot_castAdd (F : FreeDiagram p n links free) (i : Fin links) (f : Fin 2) :
    F.endpointSlot (Fin.castAdd free i, f) = F.diagram.endpoint (i, f) := by
  exact Fin.append_left _ _ i

@[simp]
theorem endpointSlot_natAdd (F : FreeDiagram p n links free) (k : Fin free) (f : Fin 2) :
    F.endpointSlot (Fin.natAdd links k, f) = F.site k := by
  exact Fin.append_right _ _ k

/-- Distinct records write to disjoint processor slots (only the two halves of a self-link
coincide). -/
theorem endpointSlot_fst_eq (F : FreeDiagram p n links free) {u v : Fin (links + free) × Fin 2}
    (h : F.endpointSlot u = F.endpointSlot v) : u.1 = v.1 := by
  obtain ⟨i, f⟩ := u
  obtain ⟨j, g⟩ := v
  revert h
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;>
    simp only [endpointSlot_castAdd, endpointSlot_natAdd]
  · exact fun h => congrArg (Fin.castAdd free) (congrArg Prod.fst (F.diagram.endpoint.injective h))
  · exact fun h => (F.disjoint b (a, f) h.symm).elim
  · exact fun h => (F.disjoint a (b, g) h).elim
  · exact fun h => congrArg (Fin.natAdd links) (F.site.injective h)

/-- The occupied slots are the linked endpoints together with the free exterior sites. -/
theorem range_endpointSlot (F : FreeDiagram p n links free) :
    Set.range F.endpointSlot = Set.range F.diagram.endpoint ∪ Set.range F.site := by
  ext s
  constructor
  · rintro ⟨⟨i, f⟩, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · exact Or.inl ⟨(j, f), (F.endpointSlot_castAdd j f).symm⟩
    · exact Or.inr ⟨k, (F.endpointSlot_natAdd k f).symm⟩
  · rintro (⟨⟨i, f⟩, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨(Fin.castAdd free i, f), F.endpointSlot_castAdd i f⟩
    · exact ⟨(Fin.natAdd links k, 0), F.endpointSlot_natAdd k 0⟩

/-- Linked endpoints and free exterior sites together occupy at most all `p * n` slots. -/
theorem two_mul_links_add_free_le (F : FreeDiagram p n links free) :
    2 * links + free ≤ p * n := by
  have h := Fintype.card_le_of_injective _
    (F.diagram.endpoint.injective.sumElim F.site.injective (fun u i => (F.disjoint i u).symm))
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- Combined link and free-site records number at most `p * n`. -/
theorem links_add_free_le (F : FreeDiagram p n links free) : links + free ≤ p * n := by
  have := F.two_mul_links_add_free_le
  omega

/-- The combined link and self-link endpoint tape fits in the unguessed certificate interval. -/
theorem endpoint_tape_le (F : FreeDiagram p n links free) (hn : 0 < n) :
    4 * (links + free) ≤ p * (2 * n - 1) * 6 := by
  have h := F.links_add_free_le
  have hh := Nat.mul_le_mul_left p (show 4 * n ≤ (2 * n - 1) * 6 by omega)
  rw [Nat.mul_assoc]
  rw [show p * (4 * n) = 4 * (p * n) by ring] at hh
  omega

/-- The wiring word seen by processor `i` at bit `j` under a joint assignment to the links and
free exterior sites. -/
noncomputable def word (F : FreeDiagram p n links free) (bits : BitString (links + free))
    (i : Fin p) (j : Fin n) : Bool :=
  LinkerWords.word
    (ExteriorChoices.assignedDiagram F.diagram F.site (fun k => bits (Fin.natAdd links k)))
    (fun l => bits (Fin.castAdd free l)) i j

/-- Splitting a joint assignment recovers `assignedDiagram` applied to the exterior bits. -/
theorem word_append (F : FreeDiagram p n links free) (β : BitString links) (τ : BitString free) :
    F.word (Fin.append β τ) =
      LinkerWords.word (ExteriorChoices.assignedDiagram F.diagram F.site τ) β := by
  unfold word
  have hβ : (fun l => Fin.append β τ (Fin.castAdd free l)) = β := by
    funext l; exact Fin.append_left β τ l
  have hτ : (fun k => Fin.append β τ (Fin.natAdd links k)) = τ := by
    funext k; exact Fin.append_right β τ k
  rw [hβ, hτ]

/-- A linked cell reads its link bit. -/
theorem word_endpoint (F : FreeDiagram p n links free) (bits : BitString (links + free))
    (u : Fin links × Fin 2) :
    F.word bits (F.diagram.endpoint u).1 (F.diagram.endpoint u).2 =
      bits (Fin.castAdd free u.1) := by
  unfold word
  simpa only [VerifierDiagram.assignedDiagram_endpoint] using
    VerifierDiagram.word_endpoint
      (ExteriorChoices.assignedDiagram F.diagram F.site (fun k => bits (Fin.natAdd links k)))
      (fun l => bits (Fin.castAdd free l)) u

/-- A free exterior site reads its self-link bit. -/
theorem word_site (F : FreeDiagram p n links free) (bits : BitString (links + free))
    (k : Fin free) :
    F.word bits (F.site k).1 (F.site k).2 = bits (Fin.natAdd links k) := by
  unfold word
  have hnot : F.site k ∉ Set.range
      (ExteriorChoices.assignedDiagram F.diagram F.site
        (fun k => bits (Fin.natAdd links k))).endpoint := by
    rintro ⟨u, hu⟩
    rw [VerifierDiagram.assignedDiagram_endpoint] at hu
    exact F.disjoint k u hu.symm
  rw [VerifierDiagram.word_of_not_linked _ _ _ hnot]
  exact VerifierDiagram.assignedDiagram_literal_site F.diagram F.site _ k

/-- Any remaining slot reads the diagram's template literal. -/
theorem word_of_not_mem (F : FreeDiagram p n links free) (bits : BitString (links + free))
    (s : Slot p n) (hs : s ∉ Set.range F.endpointSlot) :
    F.word bits s.1 s.2 = F.diagram.literal s := by
  rw [range_endpointSlot, Set.mem_union, not_or] at hs
  unfold word
  have hnot : s ∉ Set.range
      (ExteriorChoices.assignedDiagram F.diagram F.site
        (fun k => bits (Fin.natAdd links k))).endpoint := by
    simpa only [VerifierDiagram.assignedDiagram_endpoint] using hs.1
  rw [VerifierDiagram.word_of_not_linked _ _ _ hnot]
  exact VerifierDiagram.assignedDiagram_literal_of_not_site F.diagram F.site _ s hs.2

/-- The canonical physical tape of endpoint and self-link coordinates. -/
structure EndpointTape (F : FreeDiagram p n links free) (src : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The processor of each endpoint record. -/
  processor : ∀ u : Fin (links + free) × Fin 2,
    mem (src + 4 * u.1.val + 2 * u.2.val) = (F.endpointSlot u).1.val
  /-- The bit offset of each endpoint record. -/
  slot : ∀ u : Fin (links + free) × Fin 2,
    mem (src + 4 * u.1.val + 2 * u.2.val + 1) = (F.endpointSlot u).2.val

/-- Every slot outside both links and free exterior sites carries its template literal. -/
@[expose] def LiteralTape (F : FreeDiagram p n links free) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ s, s ∉ Set.range F.endpointSlot → mem (address base s) = (F.diagram.literal s).toNat

/-- Fill both linked endpoints and self-linked free exterior sites with their sampled bits,
preserving all other memory cells. -/
noncomputable def install (F : FreeDiagram p n links free) (base : ℕ)
    (mem : ℕ → ℕ) (bits : BitString (links + free)) : ℕ → ℕ :=
  Function.extend (address base ∘ F.endpointSlot) (fun u => (bits u.1).toNat) mem

private theorem slot_fst (F : FreeDiagram p n links free) :
    Function.FactorsThrough Prod.fst F.endpointSlot :=
  fun _ _ h => F.endpointSlot_fst_eq h

private theorem install_slot (F : FreeDiagram p n links free) (base : ℕ) (mem : ℕ → ℕ)
    (bits : BitString (links + free)) (u : Fin (links + free) × Fin 2) :
    F.install base mem bits (address base (F.endpointSlot u)) = (bits u.1).toNat :=
  (slotValues F.slot_fst base bits).extend_apply mem u

theorem install_endpoint (F : FreeDiagram p n links free) (base : ℕ) (mem : ℕ → ℕ)
    (bits : BitString (links + free)) (u : Fin links × Fin 2) :
    F.install base mem bits (address base (F.diagram.endpoint u)) =
      (bits (Fin.castAdd free u.1)).toNat := by
  simpa only [endpointSlot_castAdd] using F.install_slot base mem bits (Fin.castAdd free u.1, u.2)

theorem install_site (F : FreeDiagram p n links free) (base : ℕ) (mem : ℕ → ℕ)
    (bits : BitString (links + free)) (k : Fin free) :
    F.install base mem bits (address base (F.site k)) =
      (bits (Fin.natAdd links k)).toNat := by
  simpa only [endpointSlot_natAdd] using F.install_slot base mem bits (Fin.natAdd links k, 0)

theorem install_unlinked (F : FreeDiagram p n links free) (base : ℕ) (mem : ℕ → ℕ)
    (bits : BitString (links + free)) {a : ℕ} (ha : a ∉ Set.range (address base ∘ F.endpointSlot)) :
    F.install base mem bits a = mem a := by
  exact Function.extend_apply' _ _ _ ha

theorem install_word (F : FreeDiagram p n links free) (base : ℕ) (mem : ℕ → ℕ)
    (hlit : F.LiteralTape base mem) (bits : BitString (links + free)) (i : Fin p) (j : Fin n) :
    F.install base mem bits (address base (i, j)) = (F.word bits i j).toNat := by
  change F.install base mem bits (address base (i, j)) = (F.word bits (i, j).1 (i, j).2).toNat
  by_cases he : (i, j) ∈ Set.range F.diagram.endpoint
  · obtain ⟨u, hu⟩ := he
    rw [← hu, F.install_endpoint, F.word_endpoint]
  · by_cases hs : (i, j) ∈ Set.range F.site
    · obtain ⟨k, hk⟩ := hs
      rw [← hk, F.install_site, F.word_site]
    · have hnot : (i, j) ∉ Set.range F.endpointSlot := by
        rw [range_endpointSlot, Set.mem_union, not_or]
        exact ⟨he, hs⟩
      have haddr : address base (i, j) ∉ Set.range (address base ∘ F.endpointSlot) := by
        rintro ⟨u, hu⟩
        exact hnot ⟨u, address_injective base hu⟩
      rw [F.install_unlinked base mem bits haddr, F.word_of_not_mem bits (i, j) hnot]
      exact hlit (i, j) hnot

theorem install_injective (F : FreeDiagram p n links free) (base : ℕ) (mem : ℕ → ℕ) :
    Function.Injective (F.install base mem) := by
  exact installed_injective F.slot_fst base mem

/-- The unchanged native linker program draws one fair bit per ordinary link and one fair bit
per self-linked free exterior site. -/
theorem exec (F : FreeDiagram p n links free) (w src base : ℕ) (mem : ℕ → ℕ)
    (hsep : src + 4 * (links + free) ≤ base) (hfit : Fits w (base + p * n))
    (htape : F.EndpointTape src mem) :
    ExecRandLaw w code (initial src (links + free) base n mem)
      (fun y => ∀ j, j ∉ Set.range (address base ∘ F.endpointSlot) → y.mem j = mem j)
      (ticks (links + free)) (links + free) (·.mem)
      ((PMF.uniformOfFintype (BitString (links + free))).map (F.install base mem)) ∧
    AtDepth (links + free) (codeComp w code (initial src (links + free) base n mem)) := by
  exact exec_slots F.endpointSlot F.slot_fst w src base mem hsep hfit htape.processor htape.slot

/-- Continuation of the unchanged native linker with a fixed suffix, sampling both links and
free exterior sites uniformly. -/
theorem linked_exec {r : ℕ} (F : FreeDiagram p n links free)
    (tail : Code .exact r) (out : Fin r) (w src base T R depth : ℕ) (x : Data r)
    (ν : BitString (links + free) → PMF Bool) (protect : ℕ → Prop)
    (hsep : src + 4 * (links + free) ≤ base) (hfit : Fits w (base + p * n))
    (htape : F.EndpointTape src x.mem)
    (hprotect : ∀ j, protect j → j ∉ Set.range (address base ∘ F.endpointSlot))
    (htail : ∀ bits : BitString (links + free),
      let a : Data r := ⟨x.regs, F.install base x.mem bits⟩
      ExecRandLaw w tail a
        (fun y => y.regs out ≤ 1 ∧ ∀ j, protect j → y.mem j = a.mem j)
        T R (fun y => decide (y.regs out = 1)) (ν bits) ∧
      AtDepth depth (codeComp w tail a)) :
    ExecRandLaw w (linked tail) (linkedInput src (links + free) base n x)
      (fun y => y.regs (linkedOut out) ≤ 1 ∧ ∀ j, protect j → y.mem j = x.mem j)
      (ticks (links + free) + T) (links + free + R) (fun y => decide (y.regs (linkedOut out) = 1))
      ((PMF.uniformOfFintype (BitString (links + free))).bind ν) ∧
    AtDepth (links + free + depth)
      (codeComp w (linked tail) (linkedInput src (links + free) base n x)) :=
  linked_exec_of_install tail out w src base T R depth x ν protect
    (F.install base x.mem) (F.install_injective base x.mem)
    (F.exec w src base x.mem hsep hfit htape)
    (fun bits j hj => F.install_unlinked base x.mem bits (hprotect j hj)) htail

/-- Completed public-path count for the unchanged linked program on a `FreeDiagram`. -/
theorem linked_completed_count {α : Type} [Fintype α] [Nonempty α] {r : ℕ}
    (F : FreeDiagram p n links free) (tail : Code .exact r) (out : Fin r)
    (w src base T R depth clock : ℕ) (x : Data r)
    (accept : BitString (links + free) → α → Bool) (hcard : Fintype.card α = 2 ^ depth)
    (hsep : src + 4 * (links + free) ≤ base) (hfit : Fits w (base + p * n)) (hn : Fits w n)
    (h₁ : Fits w 1) (hx : x.Bounded w) (htape : F.EndpointTape src x.mem)
    (hclock : ticks (links + free) + T + 1 ≤ clock)
    (htail : ∀ bits : BitString (links + free),
      let a : Data r := ⟨x.regs, F.install base x.mem bits⟩
      ExecRandLaw w tail a (fun y => y.regs out ≤ 1) T R (fun y => decide (y.regs out = 1))
        ((PMF.uniformOfFintype α).map (accept bits)) ∧ AtDepth depth (codeComp w tail a))
    (wanted : Bool) :
    (∑ slots : Fin clock → BinaryChoice.Slot w,
      (replay w ((linked tail).program (linkedOut out)) clock slots
        (.running ⟨0, linkedInput src (links + free) base n x⟩)).elim 0
        fun c => if c.accepts = wanted then 1 else 0) =
      Nat.card {ab : BitString (links + free) × α // accept ab.1 ab.2 = wanted} :=
  count_of_install tail out w src base T R depth clock x accept hcard
    (F.install base x.mem) (F.install_injective base x.mem)
    (F.exec w src base x.mem hsep hfit htape)
    (linkedInput_bounded src base x hsep hfit hn h₁ hx) hclock htail wanted

end FreeDiagram

end Cslib.WordRAM.RegisterTrace.Compiler.LinkerWords

end
