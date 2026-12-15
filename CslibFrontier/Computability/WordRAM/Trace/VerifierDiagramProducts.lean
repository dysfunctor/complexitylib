/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramRows
public import CslibFrontier.Computability.WordRAM.Trace.PackedAugmentedPublicCount
public import CslibFrontier.Computability.WordRAM.Trace.PackedGraphContraction
import all CslibFrontier.Computability.WordRAM.Trace.ChunkProcessor
import all CslibFrontier.Computability.WordRAM.Trace.CheckerSlots
import all CslibFrontier.Computability.WordRAM.Trace.PackedCheckerGraph
import all CslibFrontier.Computability.WordRAM.Trace.PackedVertex
import all CslibFrontier.Computability.WordRAM.Trace.StreamReadback
import all CslibFrontier.Computability.WordRAM.Trace.PackedGraphContraction
import all CslibFrontier.Computability.WordRAM.Trace.PackedAugmentedPublicCount
import all CslibFrontier.Computability.WordRAM.Trace.PackedExteriorLinks
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedExteriorLinks
import all CslibFrontier.Computability.WordRAM.Trace.LinkerWords.PackedGraph
import all CslibFrontier.Computability.WordRAM.Trace.PairSweepMatching
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleLinker
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleBoundary
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleDiagram
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleTerminal
import all CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramRows
import Mathlib.Tactic.FinCases

/-!
# Row products of the verifier diagram

Fix the exterior bits `τ` and the link bits `β` of the verifier diagram. Every packed incidence
slot of the checker rows then carries one bit, and these bits form a port labelling `ℓ` of the
canonical circuit graph (`verifierPorts`). This labelling is the summation variable of
`packedGraphContraction`. The rows of the diagram factor as follows.

* A checker row is its packed checker template evaluated at `ℓ`. The template's literal cells
  are never linked, assigned or pinned: links, exterior sites and pins all sit on incidence
  slots or on the private ends of stream links.
* A private row is the processor word of its chunk. Each chunk bit is linked to the copy port
  of a stream output, so it reads that port's bit under `ℓ`.
* A blank row is the processor word of an all-false chunk.

* `verifierPorts`: the port labelling read off the diagram.
* `prod_verifierDiagram_rows`: the product of the signed row counts, for any spec.
* `prod_augmentedVerifierDiagram_rows`: the same for the augmented public graph, when the blank
  processor word counts one. The product is then the summand of `packedGraphContraction` at
  `ℓ`, without its pair and pin tests.
-/

public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace.Jobs RegisterTrace.Jobs.CheckerPins
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.VerifierDiagram

section Templates

/-- A source slot of one checker record is one of its last three fields. -/
private theorem recordSlots_inr {α : Type} (k : Kind) (p : Fin 3 → α) {j : ℕ} {x : α}
    (h : (recordSlots k p)[j]? = some (.inr x)) : ∃ c : Fin 3, j = 9 + c.val := by
  unfold recordSlots at h
  rcases j with _ | j
  · simp at h
  · rw [List.getElem?_cons_succ] at h
    by_cases hj : j < 8
    · rw [List.getElem?_append_left (by simpa using hj), List.getElem?_ofFn] at h
      simp [hj] at h
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_ofFn] at h
      simp only [List.length_ofFn] at h
      split at h
      · exact ⟨⟨j - 8, by omega⟩, by simp only; omega⟩
      · simp at h

/-- A source slot of a run of checker records is a last field of one record. -/
private theorem flatMap_recordSlots_inr {α : Type} (vs : List (Kind × (Fin 3 → α))) {j : ℕ}
    {x : α} (h : (vs.flatMap fun v => recordSlots v.1 v.2)[j]? = some (.inr x)) :
    ∃ k < vs.length, ∃ c : Fin 3, j = 12 * k + 9 + c.val := by
  induction vs generalizing j with
  | nil => simp at h
  | cons v vs ih =>
    have hl : (recordSlots v.1 v.2).length = 12 := by simp [recordSlots]
    rw [List.flatMap_cons] at h
    by_cases hj : j < 12
    · rw [List.getElem?_append_left (by omega)] at h
      obtain ⟨c, hc⟩ := recordSlots_inr v.1 v.2 h
      exact ⟨0, by simp, c, by omega⟩
    · rw [List.getElem?_append_right (by omega), hl] at h
      obtain ⟨k, hk, c, hc⟩ := ih h
      exact ⟨k + 1, by simp only [List.length_cons]; omega, c, by omega⟩

/-- A source slot of one checker word is an incidence field of one of its records. -/
private theorem checkerSlots_inr {α : Type} (program : Desc) (n : ℕ)
    (vs : List (Kind × (Fin 3 → α))) {j : ℕ} {x : α}
    (h : (checkerSlots program n vs)[j]? = some (.inr x)) :
    ∃ k < vs.length, ∃ c : Fin 3,
      j = (delimit (eDesc program)).length + 12 * k + 9 + c.val := by
  unfold checkerSlots at h
  dsimp only at h
  by_cases hj : j < ((delimit (eDesc program)).map (Sum.inl : Bool → Bool ⊕ α) ++
      vs.flatMap (fun v => recordSlots v.1 v.2)).length
  · rw [List.getElem?_append_left hj] at h
    by_cases hj' : j < (delimit (eDesc program)).length
    · rw [List.getElem?_append_left (by simpa using hj')] at h
      simp at h
    · rw [List.getElem?_append_right (by simp only [List.length_map]; omega)] at h
      simp only [List.length_map] at h
      obtain ⟨k, hk, c, hc⟩ := flatMap_recordSlots_inr vs h
      exact ⟨k, hk, c, by omega⟩
  · rw [List.getElem?_append_right (by omega), ← List.replicate_succ,
      List.getElem?_replicate] at h
    split at h <;> simp at h

open scoped Nat in
/-- A source slot of the packed checker words is a packed incidence slot. -/
private theorem checkerWords_inr {α : Type} (program : Desc) (n : ℕ)
    (vs : List (Kind × (Fin 3 → α))) {i j : ℕ} {x : α}
    (h : ((checkerWords program n vs)[i]?).bind (fun word => word[j]?) = some (.inr x)) :
    ∃ v < vs.length, ∃ c : Fin 3, i = v / (n / 24) ∧
      j = (delimit (eDesc program)).length + 12 * (v % (n / 24)) + 9 + c.val := by
  unfold checkerWords at h
  rw [List.getElem?_map] at h
  have hi : i < (vertexBatches n vs).length := by
    by_contra hi
    rw [List.getElem?_eq_none (by omega)] at h
    simp at h
  rw [List.getElem?_eq_getElem hi] at h
  simp only [Option.map_some, Option.bind_some] at h
  have hb : (vertexBatches n vs)[i] = (vs.drop (n / 24 * i)).take (n / 24) :=
    splitReplicate_get (n / 24) _ i (by simpa only [vertexBatches_length] using hi) vs
  rw [hb] at h
  obtain ⟨k, hk, c, hc⟩ := checkerSlots_inr program n _ h
  simp only [List.length_take, List.length_drop, Nat.lt_min] at hk
  have hcap : 0 < n / 24 := by omega
  refine ⟨n / 24 * i + k, by omega, c, ?_, ?_⟩
  · rw [Nat.mul_add_div hcap, Nat.div_eq_of_lt hk.1, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hk.1]
    exact hc

/-- A source slot of the interleaved chunk fields reads the chunk position at an odd offset. -/
private theorem dataSlots_inr {α : Type} (xs : List α) {k : ℕ} {y : α}
    (h : (dataSlots xs)[k]? = some (.inr y)) : ∃ i, k = 2 * i + 1 ∧ xs[i]? = some y := by
  induction xs generalizing k with
  | nil => simp [dataSlots] at h
  | cons x xs ih =>
    have hcons : dataSlots (x :: xs) = .inl true :: .inr x :: dataSlots xs := rfl
    rw [hcons] at h
    rcases k with _ | _ | k
    · simp at h
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Sum.inr.injEq] at h
      exact ⟨0, rfl, by simp [h]⟩
    · rw [List.getElem?_cons_succ, List.getElem?_cons_succ] at h
      obtain ⟨i, hi, hx⟩ := ih h
      exact ⟨i + 1, by omega, by simpa using hx⟩

/-- The only source slots of a private processor word are its chunk slot addresses. -/
private theorem processorSlots_inr (program : Desc) (n : ℕ) {j : ℕ} {b : Fin (n / 8)}
    (h : (processorSlots program n)[j]? = some (.inr b)) :
    j = processorSlotAddress program n b := by
  unfold processorSlots at h
  dsimp only at h
  let P := processorSlotPrefix program n
  let d := dataSlots (List.ofFn (id : Fin (n / 8) → Fin (n / 8)))
  change ((P.map Sum.inl ++ d ++ [Sum.inl false]) ++ List.replicate
    (n - (P.map Sum.inl ++ d ++ [Sum.inl false]).length) (Sum.inl false))[j]? = _ at h
  by_cases hj : j < (P.map Sum.inl ++ d ++ [Sum.inl false]).length
  · rw [List.getElem?_append_left hj] at h
    by_cases hj2 : j < (P.map Sum.inl ++ d).length
    · rw [List.getElem?_append_left hj2] at h
      by_cases hj3 : j < P.length
      · rw [List.getElem?_append_left (by simpa using hj3)] at h
        simp [hj3] at h
      · rw [List.getElem?_append_right (by simp only [List.length_map]; omega)] at h
        simp only [List.length_map] at h
        obtain ⟨i, hi, hx⟩ := dataSlots_inr _ h
        rw [List.getElem?_ofFn] at hx
        split at hx
        · simp only [id_eq, Option.some.injEq] at hx
          subst hx
          change j = P.length + 2 * i + 1
          omega
        · simp at hx
    · rw [List.getElem?_append_right (by omega)] at h
      simp only [List.length_append, List.getElem?_singleton] at h
      split at h <;> simp at h
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate] at h
    split at h <;> simp at h

private theorem blocks_getElem? (k : ℕ) :
    ∀ (m : ℕ) (l : List Bool) (c : ℕ), (blocks k m l)[c]? =
      if c < m then some ((l.drop (k * c)).take k) else none
  | 0, _, _ => by simp [blocks]
  | m + 1, l, 0 => by simp [blocks]
  | m + 1, l, c + 1 => by
    simp only [blocks, List.getElem?_cons_succ, blocks_getElem? k m (l.drop k) c, List.drop_drop]
    by_cases hc : c < m
    · rw [ite_eq_left hc, ite_eq_left (by omega), Nat.mul_succ, Nat.add_comm (k * c) k]
    · rw [ite_eq_right hc, ite_eq_right (by omega)]

/-- The fixed-width blocks of a flat stream, indexed by chunk and bit. -/
private theorem blocks_ofFn (k m : ℕ) (bits : Fin (m * k) → Bool) :
    blocks k m (List.ofFn bits) =
      List.ofFn fun c : Fin m => List.ofFn fun b : Fin k => bits (finProdFinEquiv (c, b)) := by
  apply List.ext_getElem?
  intro c
  rw [blocks_getElem?, List.getElem?_ofFn]
  by_cases hc : c < m
  · rw [ite_eq_left hc, dite_eq_left hc, Option.some.injEq]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_ofFn]
      have : k * c + k ≤ m * k := by
        rw [Nat.mul_comm m k, ← Nat.mul_succ]
        exact Nat.mul_le_mul_left k hc
      omega
    · intro b h1 h2
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      congr 1
      apply Fin.ext
      simp only [finProdFinEquiv_apply_val]
      omega
  · rw [ite_eq_right hc, dite_eq_right hc]

end Templates

section Cells

variable {a o : ℕ} {C : Circuit signature a o} {checker processor : Desc} {src n R count : ℕ}

/-- The port labelling read off the verifier diagram: each raw port of the canonical graph
reads the word bit at its packed incidence slot. It ranges over the summation variable of
`packedGraphContraction`. -/
noncomputable def verifierPorts (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (τ : BitString (Fintype.card (spec.Site (a + C.size))))
    (β : BitString (2 * (consumerLayout C (nativeLayout C
      (rectangle C checker processor src n R).circuitBase).consumers).count + count * (n / 8))) :
    PortAssignment C := fun v k =>
  let s := liftSlots ((Nat.le_add_right ..).trans hcap)
    (packedIncidenceSlot checker n _ (by omega) hh (v, k))
  LinkerWords.word (verifierDiagram spec hn hh hp pins hpin description hcap τ) β s.1 s.2

/-- Every linked cell of the rectangle diagram is a packed incidence slot or the private end
of a stream link. -/
private theorem rectangleDiagram_endpoint_cases (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (u : Fin (2 * (consumerLayout C (nativeLayout C
      (rectangle C checker processor src n R).circuitBase).consumers).count + count * (n / 8)))
    (j : Fin 2) :
    let D := rectangleDiagram C checker processor src n R count hn hh hp pins hpin description hcap
    (∃ q, D.endpoint (u, j) = liftSlots ((Nat.le_add_right ..).trans hcap)
      (packedIncidenceSlot checker n (a + C.size + o + (orderedConsumers C).length)
        (by omega) hh q)) ∨
      ∃ i, D.endpoint (u, j) = D.endpoint (Fin.natAdd _ i, 1) := by
  intro D
  induction u using Fin.addCases with
  | left u =>
    left
    dsimp only [D, rectangleDiagram, id_eq]
    rw [appendEndpoints_left]
    exact ⟨_, rfl⟩
  | right i =>
    fin_cases j
    · left
      refine ⟨(outputVertex C (pins i)
        (nativeLayout C (rectangle C checker processor src n R).circuitBase).consumers, 1), ?_⟩
      dsimp only [D, rectangleDiagram, id_eq]
      rw [appendEndpoints_right]
      apply Prod.ext <;> apply Fin.ext <;> rfl
    · exact .inr ⟨i, rfl⟩

/-- The private end of a stream link sits in the private row of its chunk, at the slot
address of its bit. -/
private theorem rectangleDiagram_target (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (i : Fin (count * (n / 8))) :
    let D := rectangleDiagram C checker processor src n R count hn hh hp pins hpin description hcap
    (D.endpoint (Fin.natAdd _ i, 1)).1.val =
        (rectangle C checker processor src n R).checkerCount + (finProdFinEquiv.symm i).1.val ∧
      (D.endpoint (Fin.natAdd _ i, 1)).2.val =
        processorSlotAddress processor n (finProdFinEquiv.symm i).2 := by
  intro D
  dsimp only [D, rectangleDiagram, id_eq]
  rw [appendEndpoints_right]
  exact ⟨rfl, rfl⟩

/-- The checker end of a stream link is the copy port of its output vertex. -/
private theorem rectangleDiagram_source (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (i : Fin (count * (n / 8))) :
    let D := rectangleDiagram C checker processor src n R count hn hh hp pins hpin description hcap
    D.endpoint (Fin.natAdd _ i, 0) = liftSlots ((Nat.le_add_right ..).trans hcap)
      (packedIncidenceSlot checker n (a + C.size + o + (orderedConsumers C).length) (by omega) hh
        (outputVertex C (pins i)
          (nativeLayout C (rectangle C checker processor src n R).circuitBase).consumers, 1)) := by
  intro D
  dsimp only [D, rectangleDiagram, id_eq]
  rw [appendEndpoints_right]
  apply Prod.ext <;> apply Fin.ext <;> rfl

/-- Every exterior site is a packed incidence slot. -/
private theorem rectangleExteriorSites_incidence (spec : ExteriorSpec a o) (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) (description : ℕ → ℕ)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R)
    (x : spec.Site (a + C.size)) :
    ∃ q, rectangleExteriorSites spec hn hh description hR x = liftSlots hR
      (packedIncidenceSlot checker n (a + C.size + o + (orderedConsumers C).length) hn hh q) := by
  rcases x with w | i | j
  · obtain ⟨v, hv⟩ := rectangleTerminalSites_third hn hh description hR w
    exact ⟨(v, 2), hv⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- A cell that is neither a packed incidence slot nor the private end of a stream link
reads the rectangle's literal template. -/
private theorem verifierDiagram_word_plain (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (τ : BitString (Fintype.card (spec.Site (a + C.size))))
    (β : BitString (2 * (consumerLayout C (nativeLayout C
      (rectangle C checker processor src n R).circuitBase).consumers).count + count * (n / 8)))
    (s : LinkerWords.Slot R n)
    (hs1 : ∀ q, s ≠ liftSlots ((Nat.le_add_right ..).trans hcap)
      (packedIncidenceSlot checker n (a + C.size + o + (orderedConsumers C).length)
        (by omega) hh q))
    (hs2 : ∀ i, s ≠ (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
      description hcap).endpoint (Fin.natAdd _ i, 1)) :
    let J := rectangle C checker processor src n R
    let N := nativeLayout C J.circuitBase
    LinkerWords.word (verifierDiagram spec hn hh hp pins hpin description hcap τ) β s.1 s.2 =
      rectangleLiteral checker processor J.checkerCount N.opcodes N.tags C s := by
  intro J N
  let hR : J.checkerCount ≤ R := (Nat.le_add_right ..).trans hcap
  let D := rectangleDiagram C checker processor src n R count hn hh hp pins hpin description hcap
  have hlink : s ∉ Set.range D.endpoint := by
    rintro ⟨⟨u, j⟩, hu⟩
    rcases rectangleDiagram_endpoint_cases hn hh hp pins hpin description hcap u j with
      ⟨q, hq⟩ | ⟨i, hi⟩
    · exact hs1 q (hu.symm.trans hq)
    · exact hs2 i (hu.symm.trans hi)
  have hsite : s ∉ Set.range ((Fintype.equivFin _).symm.toEmbedding.trans
      (rectangleExteriorSites spec (by omega) hh description hR)) := by
    rintro ⟨x, hx⟩
    obtain ⟨q, hq⟩ := rectangleExteriorSites_incidence spec (by omega) hh description hR
      ((Fintype.equivFin _).symm x)
    exact hs1 q (hx.symm.trans hq)
  have hpin : rectanglePin spec (by omega) hh hR s = none := by
    apply ExteriorSpec.pin_of_not_mem
    · rintro ⟨i, hi⟩
      exact hs1 _ hi.symm
    · rintro ⟨j, hj⟩
      exact hs1 _ hj.symm
  unfold verifierDiagram
  dsimp only
  rw [word_assigned_pinnedDiagram _ _ _ _ _ s hlink, Function.extend_apply' _ _ _ hsite, hpin]
  rfl

/-- The private end of a stream link reads the copy port of its output vertex. -/
private theorem verifierDiagram_word_target (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (τ : BitString (Fintype.card (spec.Site (a + C.size))))
    (β : BitString (2 * (consumerLayout C (nativeLayout C
      (rectangle C checker processor src n R).circuitBase).consumers).count + count * (n / 8)))
    (i : Fin (count * (n / 8))) :
    let D := rectangleDiagram C checker processor src n R count hn hh hp pins hpin description hcap
    LinkerWords.word (verifierDiagram spec hn hh hp pins hpin description hcap τ) β
        (D.endpoint (Fin.natAdd _ i, 1)).1 (D.endpoint (Fin.natAdd _ i, 1)).2 =
      verifierPorts spec hn hh hp pins hpin description hcap τ β
        (outputVertex C (pins i)
          (nativeLayout C (rectangle C checker processor src n R).circuitBase).consumers) 1 := by
  intro D
  let D' := verifierDiagram spec hn hh hp pins hpin description hcap τ
  have hE : D'.endpoint = D.endpoint := by
    unfold D' verifierDiagram
    dsimp only
    rw [assignedDiagram_endpoint, pinnedDiagram_endpoint]
  have h1 := word_endpoint D' β (Fin.natAdd _ i, 1)
  have h0 := word_endpoint D' β (Fin.natAdd _ i, 0)
  rw [hE] at h1 h0
  rw [rectangleDiagram_source hn hh hp pins hpin description hcap i] at h0
  exact h1.trans h0.symm

end Cells

section RowWords

variable {a o : ℕ} {C : Circuit signature a o} {checker processor : Desc} {src n R count : ℕ}

/-- The packed checker words have the full processor width. -/
private theorem length_mem_checkerWords {α : Type} (program : Desc) (width : ℕ)
    (records : List (Kind × (Fin 3 → α)))
    (hh : 2 * ((delimit (eDesc program)).length + 1) ≤ width) {word : List (Bool ⊕ α)}
    (hw : word ∈ checkerWords program width records) : word.length = width := by
  obtain ⟨batch, hb, rfl⟩ := List.mem_map.mp hw
  have := vertexBatches_size width records hb
  exact checkerSlots_length program width batch (by omega)

/-- The `x`-th checker row of the verifier diagram is the `x`-th packed checker template,
evaluated at the port labelling `verifierPorts`. -/
private theorem verifierDiagram_checkerRow (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (τ : BitString (Fintype.card (spec.Site (a + C.size))))
    (β : BitString (2 * (consumerLayout C (nativeLayout C
      (rectangle C checker processor src n R).circuitBase).consumers).count + count * (n / 8))) :
    let J := rectangle C checker processor src n R
    let N := nativeLayout C J.circuitBase
    let words := checkerWords checker n (checkerRecords C N.opcodes N.tags)
    ∀ (x : ℕ) (hx : x < words.length) (hxR : x < R),
      List.ofFn (LinkerWords.word (verifierDiagram spec hn hh hp pins hpin description hcap τ) β
          ⟨x, hxR⟩) =
        words[x].map
          (Sum.elim id ((verifierPorts spec hn hh hp pins hpin description hcap τ β).raw C)) := by
  intro J N words x hx hxR
  let hR : J.checkerCount ≤ R := (Nat.le_add_right ..).trans hcap
  let V := a + C.size + o + (orderedConsumers C).length
  let place := packedIncidenceSlot checker n V (by omega) hh
  let ℓ := verifierPorts spec hn hh hp pins hpin description hcap τ β
  have hK : words.length = J.checkerCount := by
    simp only [words, checkerWords_length, checkerRecords_length]
    rfl
  have hwx : words[x].length = n := length_mem_checkerWords checker n _ hh (List.getElem_mem hx)
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_map, hwx]
  intro j hj _
  rw [List.length_ofFn] at hj
  have hj' : j < words[x].length := hwx ▸ hj
  rw [List.getElem_ofFn, List.getElem_map]
  have hentry : (words[x]?).bind (fun word => word[j]?) = some words[x][j] := by
    rw [List.getElem?_eq_getElem hx, Option.bind_some, List.getElem?_eq_getElem hj']
  by_cases hinc : ∃ q, (place q).1.val = x ∧ (place q).2.val = j
  · obtain ⟨⟨v, k⟩, h1, h2⟩ := hinc
    have hw : (words[x]?).bind (fun word => word[j]?) = some (.inr (3 * v.val + k.val)) := by
      rw [← h1, ← h2]
      exact checkerWords_incidence C checker n N.opcodes N.tags (by omega) hh v k
    rw [hentry, Option.some.injEq] at hw
    rw [hw, Sum.elim_inr, PortAssignment.raw_port C ℓ v k]
    exact congrArg₂
      (LinkerWords.word (verifierDiagram spec hn hh hp pins hpin description hcap τ) β)
      (Fin.ext h1.symm : (⟨x, hxR⟩ : Fin R) = (liftSlots hR (place (v, k))).1)
      (Fin.ext h2.symm : (⟨j, hj⟩ : Fin n) = (liftSlots hR (place (v, k))).2)
  · have hs1 : ∀ q, ((⟨x, hxR⟩ : Fin R), (⟨j, hj⟩ : Fin n)) ≠ liftSlots hR (place q) := by
      intro q hq
      exact hinc ⟨q, (congrArg (fun s : LinkerWords.Slot R n => s.1.val) hq).symm,
        (congrArg (fun s : LinkerWords.Slot R n => s.2.val) hq).symm⟩
    have hs2 : ∀ i, ((⟨x, hxR⟩ : Fin R), (⟨j, hj⟩ : Fin n)) ≠
        (rectangleDiagram C checker processor src n R count hn hh hp pins hpin description
          hcap).endpoint (Fin.natAdd _ i, 1) := by
      intro i hi
      have ht := (rectangleDiagram_target hn hh hp pins hpin description hcap i).1
      have hrow : x = J.checkerCount + (finProdFinEquiv.symm i).1.val :=
        (congrArg (fun s : LinkerWords.Slot R n => s.1.val) hi).trans ht
      omega
    have hplain := verifierDiagram_word_plain spec hn hh hp pins hpin description hcap τ β _ hs1 hs2
    dsimp only at hplain
    rw [hplain]
    unfold rectangleLiteral
    rw [ite_eq_left (show x < J.checkerCount by omega)]
    unfold checkerLiteral
    dsimp only
    rw [List.getElem?_map, List.getElem?_eq_getElem hx, Option.map_some, Option.bind_some,
      List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]
    cases he : words[x][j] with
    | inl b => rfl
    | inr raw =>
      exfalso
      rw [he] at hentry
      obtain ⟨v, hv, c, h1, h2⟩ := checkerWords_inr checker n _ hentry
      rw [checkerRecords_length] at hv
      exact hinc ⟨(⟨v, hv⟩, c), h1.symm, h2.symm⟩

/-- All rows after the checker use the same processor template. A data slot reads its
linked output while the chunk index is in range, and reads false on padding rows. -/
private theorem verifierDiagram_processorRow (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (τ : BitString (Fintype.card (spec.Site (a + C.size))))
    (β : BitString (2 * (consumerLayout C (nativeLayout C
      (rectangle C checker processor src n R).circuitBase).consumers).count + count * (n / 8)))
    (x : ℕ) (hxR : (rectangle C checker processor src n R).checkerCount + x < R) :
    List.ofFn (LinkerWords.word (verifierDiagram spec hn hh hp pins hpin description hcap τ) β
        ⟨_, hxR⟩) =
      processorWord processor n (List.ofFn fun b : Fin (n / 8) =>
        if h : x < count then
          exteriorValues C ((verifierPorts spec hn hh hp pins hpin description hcap τ β).raw C)
            (pins (finProdFinEquiv (⟨x, h⟩, b)))
        else false) := by
  let K := (rectangle C checker processor src n R).checkerCount
  let hR : K ≤ R := (Nat.le_add_right ..).trans hcap
  let ℓ := verifierPorts spec hn hh hp pins hpin description hcap τ β
  rw [← processorSlots_eval]
  have hlen := processorSlots_length processor n hn hp
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_map, hlen]
  intro j hj _
  rw [List.length_ofFn] at hj
  have hj' : j < (processorSlots processor n).length := by rw [hlen]; exact hj
  rw [List.getElem_ofFn, List.getElem_map]
  have hentry : (processorSlots processor n)[j]? = some (processorSlots processor n)[j] :=
    List.getElem?_eq_getElem hj'
  by_cases linked : x < count ∧ ∃ b, (processorSlots processor n)[j]? = some (.inr b)
  · obtain ⟨hx, b, hb⟩ := linked
    have hjb := processorSlots_inr processor n hb
    let i := finProdFinEquiv ((⟨x, hx⟩ : Fin count), b)
    obtain ⟨ht1, ht2⟩ := rectangleDiagram_target hn hh hp pins hpin description hcap i
    simp only [i, Equiv.symm_apply_apply] at ht1 ht2
    rw [Option.some.inj (hentry.symm.trans hb), Sum.elim_inr, dite_eq_left hx]
    refine (congrArg₂
      (LinkerWords.word (verifierDiagram spec hn hh hp pins hpin description hcap τ) β)
      (Fin.ext ht1.symm) (Fin.ext (ht2.trans hjb.symm).symm)).trans ?_
    rw [verifierDiagram_word_target spec hn hh hp pins hpin description hcap τ β i]
    exact (PortAssignment.raw_port C ℓ _ 1).symm
  have hs1 : ∀ q, ((⟨_, hxR⟩ : Fin R), (⟨j, hj⟩ : Fin n)) ≠ liftSlots hR
      (packedIncidenceSlot checker n (a + C.size + o + (orderedConsumers C).length)
        (by omega) hh q) := by
    intro q hq
    have lower : K + x < K :=
      (congrArg (fun s : LinkerWords.Slot R n => s.1.val) hq).trans_lt
        (packedIncidenceSlot checker n (a + C.size + o + (orderedConsumers C).length)
          (by omega) hh q).1.isLt
    exact (Nat.not_lt_of_ge (Nat.le_add_right ..)) lower
  have hs2 : ∀ i, ((⟨_, hxR⟩ : Fin R), (⟨j, hj⟩ : Fin n)) ≠
      (rectangleDiagram C checker processor src n R count hn hh hp pins hpin description
        hcap).endpoint (Fin.natAdd _ i, 1) := by
    intro i hi
    obtain ⟨row, col⟩ := rectangleDiagram_target hn hh hp pins hpin description hcap i
    have hx : x = (finProdFinEquiv.symm i).1.val :=
      Nat.add_left_cancel ((congrArg (fun s : LinkerWords.Slot R n => s.1.val) hi).trans row)
    have hjb : j = processorSlotAddress processor n (finProdFinEquiv.symm i).2 :=
      (congrArg (fun s : LinkerWords.Slot R n => s.2.val) hi).trans col
    exact linked ⟨hx.trans_lt (finProdFinEquiv.symm i).1.isLt, _, by
      rw [hjb]; exact processorSlotAddress_source ..⟩
  have hplain := verifierDiagram_word_plain spec hn hh hp pins hpin description hcap τ β _ hs1 hs2
  dsimp only at hplain
  rw [hplain]
  unfold rectangleLiteral
  rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right K x)), List.getElem?_map, hentry]
  cases he : (processorSlots processor n)[j] with
  | inl => rfl
  | inr b =>
    have hx : ¬ x < count := fun h => linked ⟨h, b, hentry.trans (congrArg some he)⟩
    rw [Sum.elim_inr, dite_eq_right hx]
    rfl

end RowWords

section Products

variable {a o : ℕ} {C : Circuit signature a o} {checker processor : Desc} {src n R count : ℕ}

/-- **Row products of the verifier diagram.** For fixed exterior bits `τ` and link bits `β`,
the signed product over all rows of the verifier diagram splits into three factors.

* The checker rows give the product of the packed checker templates, evaluated at the port
  labelling `ℓ = verifierPorts … τ β`. This is the summand of `packedGraphContraction` at `ℓ`.
* The `c`-th private row is the processor word of chunk `c`. Its bits are the copy ports of the
  linked outputs under `ℓ`.
* Every remaining row is the processor word of an all-false chunk. -/
theorem prod_verifierDiagram_rows (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (τ : BitString (Fintype.card (spec.Site (a + C.size))))
    (β : BitString (2 * (consumerLayout C (nativeLayout C
      (rectangle C checker processor src n R).circuitBase).consumers).count + count * (n / 8))) :
    let J := rectangle C checker processor src n R
    let N := nativeLayout C J.circuitBase
    let ℓ := verifierPorts spec hn hh hp pins hpin description hcap τ β
    ∏ q : Fin R, Signed.universalCount (List.ofFn
        (LinkerWords.word (verifierDiagram spec hn hh hp pins hpin description hcap τ) β q)) =
      ((checkerWords checker n (checkerRecords C N.opcodes N.tags)).map
          (fun word => Signed.universalCount (word.map (Sum.elim id (ℓ.raw C))))).prod *
        (∏ c : Fin count, Signed.universalCount (processorWord processor n
          (List.ofFn fun b : Fin (n / 8) =>
            exteriorValues C (ℓ.raw C) (pins (finProdFinEquiv (c, b)))))) *
        Signed.universalCount (processorWord processor n (List.replicate (n / 8) false)) ^
          (R - (J.checkerCount + count)) := by
  intro J N ℓ
  let K := J.checkerCount
  let words := checkerWords checker n (checkerRecords C N.opcodes N.tags)
  let D' := verifierDiagram spec hn hh hp pins hpin description hcap τ
  let F : ℕ → ℤ := fun x =>
    if h : x < R then Signed.universalCount (List.ofFn (LinkerWords.word D' β ⟨x, h⟩)) else 1
  have hK : words.length = K := by
    simp only [words, checkerWords_length, checkerRecords_length]
    rfl
  have hcap' : K + count ≤ R := hcap
  have hsplit := Finset.prod_range_add F (K + count) (R - (K + count))
  rw [Nat.add_sub_cancel' hcap', Finset.prod_range_add F K count] at hsplit
  have hrows : ∏ q : Fin R, Signed.universalCount (List.ofFn (LinkerWords.word D' β q)) =
      ∏ x ∈ Finset.range R, F x := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun q _ => ?_
    simp only [F, q.isLt, dite_true]
  change ∏ q : Fin R, Signed.universalCount (List.ofFn (LinkerWords.word D' β q)) = _
  rw [hrows, hsplit]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · rw [← hK, Finset.prod_range, ← List.ofFn_getElem_eq_map, List.prod_ofFn]
    refine Finset.prod_congr rfl fun x _ => ?_
    have hxR : x.val < R := by omega
    simp only [F, hxR, dite_true]
    rw [verifierDiagram_checkerRow spec hn hh hp pins hpin description hcap τ β x.val x.isLt hxR]
  · rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun c _ => ?_
    have hxR : K + c.val < R := by omega
    simp only [F, hxR, dite_true]
    rw [verifierDiagram_processorRow spec hn hh hp pins hpin description hcap τ β c.val hxR]
    simp only [c.isLt, dite_true, Fin.eta, ℓ]
  · have hb : ∀ x ∈ Finset.range (R - (K + count)), F (K + count + x) =
        Signed.universalCount (processorWord processor n (List.replicate (n / 8) false)) := by
      intro x hx
      rw [Finset.mem_range] at hx
      have hxR : K + (count + x) < R := by omega
      rw [Nat.add_assoc]
      simp only [F, hxR, dite_true]
      rw [verifierDiagram_processorRow spec hn hh hp pins hpin description hcap τ β _ hxR]
      simp [Nat.not_lt_of_ge (Nat.le_add_right count x)]
    rw [Finset.prod_congr rfl hb, Finset.prod_const, Finset.card_range]

/-- The reserved private processors of `streamProcessorWeight`, chunk by chunk. -/
private theorem streamProcessorWeight_eq_prod (processor : Desc) (w n t : ℕ)
    (bits : BitString (Writer.StreamPipeline.bitCount w n t)) :
    PublicCount.streamProcessorWeight processor w n t bits =
      ∏ c : Fin (processorCount w n t), Signed.universalCount (processorWord processor n
        (List.ofFn fun b : Fin (n / 8) => bits (finProdFinEquiv (c, b)))) := by
  unfold PublicCount.streamProcessorWeight
  rw [blocks_ofFn, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply]

open PublicCount RowAdjacency PublicBuses EventOutput PublicClock OutputBuses in
open RegisterTrace RegisterTrace.Jobs.Writer PublicWiring in
/-- **Row products of the augmented verifier diagram.** When the blank processor word counts
one, the signed product over all rows is the summand of `packedGraphContraction` at the port
labelling `ℓ = verifierPorts … τ β`, without its pair and pin tests. That is, it is the product
of the checker templates evaluated at `ℓ`, times `streamProcessorWeight` of the stream bits
that `ℓ` places on the stream outputs, as in `exteriorWeight`. -/
theorem prod_augmentedVerifierDiagram_rows (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r))
    (s : Registers r) (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t) (checker processor : Desc)
    (src R : ℕ) (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n) (description : ℕ → ℕ)
    (hblank : Signed.universalCount
      (processorWord processor n (List.replicate (n / 8) false)) = 1) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let spec := augmentedExteriorSpec w n t s
    let pins := augmentedReadOutputIndex r (w + 1) n t
    let hpin := augmentedReadOutputIndex_injective r (w + 1) n t
    ∀ (hcap : (rectangle C checker processor src n R).checkerCount +
        processorCount (w + 1) n t ≤ R)
      (τ : BitString (Fintype.card (spec.Site (_ + C.size))))
      (β : BitString (2 * (consumerLayout C (nativeLayout C
        (rectangle C checker processor src n R).circuitBase).consumers).count +
          processorCount (w + 1) n t * (n / 8))),
      let N := nativeLayout C (rectangle C checker processor src n R).circuitBase
      let ℓ := verifierPorts spec hn hh hp pins hpin description hcap τ β
      ∏ q : Fin R, Signed.universalCount (List.ofFn
          (LinkerWords.word (verifierDiagram spec hn hh hp pins hpin description hcap τ) β q)) =
        ((checkerWords checker n (checkerRecords C N.opcodes N.tags)).map
            (fun word => Signed.universalCount (word.map (Sum.elim id (ℓ.raw C))))).prod *
          streamProcessorWeight processor (w + 1) n t (exteriorValues C (ℓ.raw C) ∘ pins) := by
  intro C spec pins hpin hcap τ β N ℓ
  rw [prod_verifierDiagram_rows spec hn hh hp pins hpin description hcap τ β, hblank, one_pow,
    mul_one, streamProcessorWeight_eq_prod]
  rfl

end Products

end Cslib.WordRAM.Probe.NativeTraceCheck

end
