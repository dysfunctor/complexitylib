/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramProducts
import all CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramProducts
import all CslibFrontier.Computability.WordRAM.Trace.LinkerWords.PackedGraph
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleDiagram
import all CslibFrontier.Computability.WordRAM.Trace.NativeRectangleTerminal
import Mathlib.Tactic.FinCases

/-!
# The verifier diagram contracts to the packed graph contraction

Fix the exterior bits `τ` and the link bits `β` of the verifier diagram. The bits at the packed
incidence cells form a port labelling `verifierPorts … τ β` of the canonical circuit graph. This
reading is a bijection from the pairs `(τ, β)` onto the labellings that satisfy

* the emitted pair relations: the two ends of every internal link carry the same bit;
* the unused-port clauses of `ExteriorPins`: an unlinked cell that is not a site reads its
  template literal `false`;
* the spec's pins on the input cells and on the non-stream output cells.

Every exterior bit is a site that the labelling reads, and every link bit is read at the first
end of its link, which is a packed incidence cell: an internal pair word, or the copy port of a
stream output. So no bit is invisible, and the reindexing involves no multiplicity factor.
Combined with the row products of `prod_verifierDiagram_rows`, the sum of the signed contraction
over `τ` is the packed graph contraction summed over the inputs that agree with the pins.

* `ExteriorSpec.InputPinned`, `ExteriorSpec.OutputPinned`: agreement with the spec's pins.
* `sum_verifierDiagram_signedContraction`: the identity for any circuit and spec.
* `sum_verifierDiagram_signedContraction_stream`: the same with `streamProcessorWeight` as the
  exterior weight, when the blank processor word counts one.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.VerifierDiagram

open LinkerWords ExteriorChoices

section Cells

variable {p n links k : ℕ} {V K : Type*}

/-- The bits that a two-stage assigned diagram places on the cells `P`. -/
private noncomputable def assignedCellBits (D : Diagram p n links)
    (pin : Slot p n → Option Bool) (sites : Fin k ↪ Slot p n) (P : V × K ↪ Slot p n)
    (τ : BitString k) (β : BitString links) : V → K → Bool := fun v c =>
  LinkerWords.word (assignedDiagram (pinnedDiagram D pin) sites τ) β (P (v, c)).1 (P (v, c)).2

/-- A labelling of the cells `P` that some exterior and link bits produce: the two ends of a
link agree, and an unlinked cell that is not a site reads its pinned or template literal. -/
private def CellsAdmissible (D : Diagram p n links) (pin : Slot p n → Option Bool)
    (sites : Fin k ↪ Slot p n) (P : V × K ↪ Slot p n) (ι : V → K → Bool) : Prop :=
  (∀ u q q', D.endpoint (u, 0) = P q → D.endpoint (u, 1) = P q' → ι q.1 q.2 = ι q'.1 q'.2) ∧
    ∀ q, P q ∉ Set.range D.endpoint → P q ∉ Set.range sites →
      ι q.1 q.2 = (pin (P q)).getD (D.literal (P q))

private theorem word_assigned_endpoint (D : Diagram p n links) (pin : Slot p n → Option Bool)
    (sites : Fin k ↪ Slot p n) (τ : BitString k) (β : BitString links)
    (u : Fin links × Fin 2) :
    LinkerWords.word (assignedDiagram (pinnedDiagram D pin) sites τ) β (D.endpoint u).1
        (D.endpoint u).2 =
      β u.1 := by
  have h := word_endpoint (assignedDiagram (pinnedDiagram D pin) sites τ) β u
  rwa [assignedDiagram_endpoint, pinnedDiagram_endpoint] at h

private theorem word_assigned_site (D : Diagram p n links) (pin : Slot p n → Option Bool)
    (sites : Fin k ↪ Slot p n) (τ : BitString k) (β : BitString links) (x : Fin k)
    (hx : sites x ∉ Set.range D.endpoint) :
    LinkerWords.word (assignedDiagram (pinnedDiagram D pin) sites τ) β (sites x).1 (sites x).2 =
      τ x := by
  rw [word_assigned_pinnedDiagram D pin sites τ β (sites x) hx]
  exact sites.injective.extend_apply τ _ x

private theorem word_assigned_free (D : Diagram p n links) (pin : Slot p n → Option Bool)
    (sites : Fin k ↪ Slot p n) (τ : BitString k) (β : BitString links) (s : Slot p n)
    (hl : s ∉ Set.range D.endpoint) (hs : s ∉ Set.range sites) :
    LinkerWords.word (assignedDiagram (pinnedDiagram D pin) sites τ) β s.1 s.2 =
      (pin s).getD (D.literal s) := by
  rw [word_assigned_pinnedDiagram D pin sites τ β s hl]
  exact Function.extend_apply' _ _ _ hs

open scoped Classical in
/-- Reading the cells `P` is a bijection from the exterior and link bits onto the admissible
labellings, provided every link has a cell at its first end and every site is an unlinked
cell. -/
private theorem sum_assignedCellBits [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    {M : Type*} [AddCommMonoid M]
    (D : Diagram p n links) (pin : Slot p n → Option Bool) (sites : Fin k ↪ Slot p n)
    (P : V × K ↪ Slot p n) (hsrc : ∀ u, D.endpoint (u, 0) ∈ Set.range P)
    (hsite : ∀ x, sites x ∈ Set.range P) (hfree : ∀ x, sites x ∉ Set.range D.endpoint)
    (f : (V → K → Bool) → M) :
    ∑ τ : BitString k, ∑ β : BitString links, f (assignedCellBits D pin sites P τ β) =
      ∑ ι : V → K → Bool, if CellsAdmissible D pin sites P ι then f ι else 0 := by
  rw [← Finset.sum_filter, ← Fintype.sum_prod_type']
  let dec (ι : V → K → Bool) : BitString k × BitString links :=
    (fun x => ι (hsite x).choose.1 (hsite x).choose.2,
      fun u => ι (hsrc u).choose.1 (hsrc u).choose.2)
  refine Finset.sum_nbij' (fun x => assignedCellBits D pin sites P x.1 x.2) dec ?_ ?_ ?_ ?_ ?_
  · rintro ⟨τ, β⟩ -
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun u q q' hq hq' => ?_, fun q hl hs => ?_⟩
    · change LinkerWords.word _ β (P q).1 (P q).2 = LinkerWords.word _ β (P q').1 (P q').2
      rw [← hq, ← hq', word_assigned_endpoint, word_assigned_endpoint]
    · exact word_assigned_free D pin sites τ β (P q) hl hs
  · intro _ _
    exact Finset.mem_univ _
  · rintro ⟨τ, β⟩ -
    refine Prod.ext (funext fun x => ?_) (funext fun u => ?_)
    · change LinkerWords.word _ β (P (hsite x).choose).1 (P (hsite x).choose).2 = τ x
      rw [(hsite x).choose_spec]
      exact word_assigned_site D pin sites τ β x (hfree x)
    · change LinkerWords.word _ β (P (hsrc u).choose).1 (P (hsrc u).choose).2 = β u
      rw [(hsrc u).choose_spec]
      exact word_assigned_endpoint D pin sites _ β (u, 0)
  · intro ι hι
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι
    funext v c
    change LinkerWords.word _ (dec ι).2 (P (v, c)).1 (P (v, c)).2 = ι v c
    by_cases hl : P (v, c) ∈ Set.range D.endpoint
    · obtain ⟨⟨u, j⟩, hu⟩ := hl
      rw [← hu, word_assigned_endpoint]
      change ι (hsrc u).choose.1 (hsrc u).choose.2 = ι v c
      have h0 := (hsrc u).choose_spec
      fin_cases j
      · have hq : (hsrc u).choose = (v, c) := P.injective (h0.trans hu)
        rw [hq]
      · exact hι.1 u _ (v, c) h0.symm hu
    · by_cases hs : P (v, c) ∈ Set.range sites
      · obtain ⟨x, hx⟩ := hs
        rw [← hx, word_assigned_site D pin sites _ _ x (hx ▸ hl)]
        change ι (hsite x).choose.1 (hsite x).choose.2 = ι v c
        have hq : (hsite x).choose = (v, c) := P.injective ((hsite x).choose_spec.trans hx)
        rw [hq]
      · rw [word_assigned_free D pin sites _ _ _ hl hs]
        exact (hι.2 (v, c) hl hs).symm
  · intro _ _
    rfl

end Cells

namespace ExteriorSpec

variable {a o : ℕ} (spec : ExteriorSpec a o)

/-- An input assignment agrees with every pinned input cell of the spec. -/
abbrev InputPinned (x : BitString a) : Prop :=
  ∀ i, (spec.input i).getD (x i) = x i

/-- An output assignment agrees with every pinned output cell of the spec, except at the stream
outputs `pins`. A stream output cell is linked, so its pin never reaches a word. -/
abbrev OutputPinned {k : ℕ} (pins : Fin k → Fin o) (out : BitString o) : Prop :=
  ∀ j, (∀ i, pins i ≠ j) → (spec.output j).getD (out j) = out j

end ExteriorSpec

end Cslib.WordRAM.RegisterTrace.Compiler.VerifierDiagram

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace.Jobs RegisterTrace.Jobs.CheckerPins
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.VerifierDiagram

section Graph

variable {a o : ℕ} (C : Circuit signature a o)

/-- A consumer reads an input or a gate, never an output vertex. -/
private theorem circuitWire_lt_gates (x : CircuitConsumer C) : circuitWire C x < a + C.size := by
  rcases x with ⟨g, j⟩ | j
  · exact ((C.program.lines g).wires j).toNat_lt
  · exact (C.outputs j).toNat_lt

/-- A wire that no consumer reads keeps its own third port as upstream end. -/
private theorem upstream_of_unread (L : PairSweep.Layout) (m : ℕ → ℕ) (w : ℕ) :
    ∀ k, (∀ z < k, m (L.useBase + 2 * z) ≠ w) → upstream L m w k = 3 * w + 2
  | 0, _ => rfl
  | k + 1, h => by
    rw [upstream, ite_eq_right (h k (by omega))]
    exact upstream_of_unread L m w k fun z hz => h z (by omega)

/-- The terminal port of an output vertex is its own third port. -/
private theorem upstream_output (base : ℕ) (rest : ℕ → ℕ) (j : Fin o) :
    let G := consumerLayout C base
    upstream G (circuitConsumerMemory C G (consumerOrder C) rest) (a + C.size + j.val) G.count =
      3 * (a + C.size + j.val) + 2 := by
  intro G
  apply upstream_of_unread
  intro z hz
  rw [(circuitConsumerMemory_pair C G (consumerOrder C) rest ⟨z, hz⟩).1]
  exact ((circuitWire_lt_gates C _).trans_le (Nat.le_add_right _ _)).ne

/-- Every emitted pair word is a third port, a junction port or a consumer's receiving port. -/
private theorem pairWords_cases (base : ℕ) (rest : ℕ → ℕ)
    (e : Fin (consumerLayout C base).count × Fin 4) :
    pairWords (consumerLayout C base)
        (circuitConsumerMemory C (consumerLayout C base) (consumerOrder C) rest) e.1.val e.2 %
        3 = 2 ∨
      3 * (a + C.size + o) ≤ pairWords (consumerLayout C base)
        (circuitConsumerMemory C (consumerLayout C base) (consumerOrder C) rest) e.1.val e.2 ∨
      ∃ c : CircuitConsumer C, pairWords (consumerLayout C base)
        (circuitConsumerMemory C (consumerLayout C base) (consumerOrder C) rest) e.1.val e.2 =
          circuitOwner C c := by
  let G := consumerLayout C base
  let m := circuitConsumerMemory C G (consumerOrder C) rest
  have ht := circuitConsumerMemory_valid C G (consumerOrder C) rest le_rfl
  obtain ⟨i, j⟩ := e
  fin_cases j
  · exact .inl (upstream_bound G m _ i.val (ht.wire i.val i.isLt) i.isLt.le).2
  · right; left
    change _ ≤ 3 * (G.wireCount + i.val)
    exact Nat.mul_le_mul_left 3 (Nat.le_add_right _ _)
  · right; left
    change _ ≤ 3 * (G.wireCount + i.val) + 1
    have : 3 * G.wireCount ≤ 3 * (G.wireCount + i.val) :=
      Nat.mul_le_mul_left 3 (Nat.le_add_right _ _)
    exact this.trans (Nat.le_succ _)
  · exact .inr (.inr ⟨_, (circuitConsumerMemory_pair C G (consumerOrder C) rest i).2⟩)

/-- The receiving port of a consumer is in the original vertex region, at port zero or one of a
gate within its arity, or at port zero of an output vertex. -/
private theorem circuitOwner_cases (c : CircuitConsumer C) :
    (∃ g : Fin C.size, ∃ j < signature.Arity (C.program.lines g).op,
      circuitOwner C c = 3 * (a + g.val) + j) ∨
      ∃ j : Fin o, circuitOwner C c = 3 * (a + C.size + j.val) := by
  rcases c with ⟨g, j⟩ | j
  · exact .inl ⟨g, j.val, j.isLt, rfl⟩
  · exact .inr ⟨j, rfl⟩

end Graph

section Rectangle

variable {a o : ℕ} {C : Circuit signature a o} {checker processor : Desc} {src n R count : ℕ}

/-- The packed incidence cells of the canonical graph, in the full rectangle. -/
private def incidenceCells (hn : 24 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R) :
    (Fin (a + C.size + o + (orderedConsumers C).length) × Fin 3) ↪ LinkerWords.Slot R n :=
  (packedIncidenceSlot checker n (a + C.size + o + (orderedConsumers C).length) hn hh).trans
    (liftSlots hR)

private theorem incidenceCells_row (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hR : (rectangle C checker processor src n R).checkerCount ≤ R)
    (q : Fin (a + C.size + o + (orderedConsumers C).length) × Fin 3) :
    (incidenceCells hn hh hR q).1.val < (rectangle C checker processor src n R).checkerCount :=
  (packedIncidenceSlot checker n _ hn hh q).1.isLt

private theorem rawCoordinates_eq_iff {V : ℕ} (x : Fin (3 * V)) (q : Fin V × Fin 3) :
    rawCoordinates V x = q ↔ x.val = 3 * q.1.val + q.2.val := by
  obtain ⟨y, rfl⟩ := (rawCoordinates V).surjective q
  rw [(rawCoordinates V).injective.eq_iff, rawCoordinates_val, Fin.val_inj]

/-- Indexing a link by its consumer and pair gives the two corresponding pair words. -/
private theorem endpointOrder_pair {c : ℕ} (i : Fin c) (pair side : Fin 2) :
    LinkerWords.endpointOrder c ((LinkerWords.linkOrder c).symm (i, pair), side) =
      (i, finProdFinEquiv (pair, side)) := by
  simp [LinkerWords.endpointOrder]

/-- The consumer layout of the full rectangle's graph. -/
private abbrev rectLayout (C : Circuit signature a o) (checker processor : Desc) (src n R : ℕ) :
    PairSweep.Layout :=
  consumerLayout C (nativeLayout C (rectangle C checker processor src n R).circuitBase).consumers

/-- The consumer memory of the full rectangle's graph. -/
private abbrev rectMemory (C : Circuit signature a o) (checker processor : Desc) (src n R : ℕ)
    (description : ℕ → ℕ) : ℕ → ℕ :=
  circuitConsumerMemory C (rectLayout C checker processor src n R) (consumerOrder C)
    (consumersAfterRows C (nativeLayout C (rectangle C checker processor src n R).circuitBase)
      description)

private theorem rectTable (C : Circuit signature a o) (checker processor : Desc) (src n R : ℕ)
    (description : ℕ → ℕ) :
    ConsumerTable (rectLayout C checker processor src n R)
      (rectMemory C checker processor src n R description) :=
  circuitConsumerMemory_valid C (rectLayout C checker processor src n R) (consumerOrder C)
    (consumersAfterRows C (nativeLayout C (rectangle C checker processor src n R).circuitBase)
      description) le_rfl

variable (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
  (hp : 16 * (eDesc processor).length + 64 ≤ n)
  (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
  (description : ℕ → ℕ)
  (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)

/-- The ends of an internal link are the packed cells of two emitted pair words. -/
private theorem endpoint_castAdd (u : Fin (2 * (rectLayout C checker processor src n R).count))
    (j : Fin 2) :
    (rectangleDiagram C checker processor src n R count hn hh hp pins hpin description
        hcap).endpoint (Fin.castAdd _ u, j) =
      incidenceCells (by omega) hh ((Nat.le_add_right ..).trans hcap)
        (rawCoordinates _ (matchedPorts _ _ (rectTable C checker processor src n R description)
          (LinkerWords.endpointOrder _ (u, j)))) := by
  dsimp only [rectangleDiagram, id_eq]
  rw [appendEndpoints_left]
  rfl

/-- The cell of a pair word is the end of an internal link. -/
private theorem incidenceCells_eq_endpoint_iff
    (u : Fin (2 * (rectLayout C checker processor src n R).count)) (j : Fin 2)
    (q : Fin (a + C.size + o + (orderedConsumers C).length) × Fin 3) :
    (rectangleDiagram C checker processor src n R count hn hh hp pins hpin description
        hcap).endpoint (Fin.castAdd _ u, j) =
      incidenceCells (by omega) hh ((Nat.le_add_right ..).trans hcap) q ↔
    pairWords (rectLayout C checker processor src n R)
        (rectMemory C checker processor src n R description)
        (LinkerWords.endpointOrder _ (u, j)).1.val (LinkerWords.endpointOrder _ (u, j)).2 =
      3 * q.1.val + q.2.val := by
  rw [endpoint_castAdd, (incidenceCells _ hh _).injective.eq_iff]
  exact rawCoordinates_eq_iff _ q

/-- The second end of a stream link is in a private row, never at an incidence cell. -/
private theorem endpoint_natAdd_one_ne (i : Fin (count * (n / 8)))
    (q : Fin (a + C.size + o + (orderedConsumers C).length) × Fin 3) :
    (rectangleDiagram C checker processor src n R count hn hh hp pins hpin description
        hcap).endpoint (Fin.natAdd _ i, 1) ≠
      incidenceCells (by omega) hh ((Nat.le_add_right ..).trans hcap) q := by
  intro hu
  have hlt := incidenceCells_row (C := C) (by omega) hh ((Nat.le_add_right ..).trans hcap) q
  rw [← hu, (rectangleDiagram_target hn hh hp pins hpin description hcap i).1] at hlt
  exact (Nat.not_lt_of_ge (Nat.le_add_right ..)) hlt

/-- A packed incidence cell is linked exactly when it carries an emitted pair word or it is the
copy port of a stream output. -/
private theorem incidenceCells_mem_range_endpoint_iff
    (q : Fin (a + C.size + o + (orderedConsumers C).length) × Fin 3) :
    incidenceCells (by omega) hh ((Nat.le_add_right ..).trans hcap) q ∈
        Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
          description hcap).endpoint ↔
      (∃ e : Fin (rectLayout C checker processor src n R).count × Fin 4,
        pairWords (rectLayout C checker processor src n R)
          (rectMemory C checker processor src n R description) e.1.val e.2 =
          3 * q.1.val + q.2.val) ∨
        ∃ i, q.2.val = 1 ∧ q.1.val = a + C.size + (pins i).val := by
  let D := rectangleDiagram C checker processor src n R count hn hh hp pins hpin description hcap
  let P := incidenceCells (C := C) (by omega) hh ((Nat.le_add_right ..).trans hcap)
  have hsrc (i : Fin (count * (n / 8))) : D.endpoint (Fin.natAdd _ i, 0) =
      P (outputVertex C (pins i)
        (nativeLayout C (rectangle C checker processor src n R).circuitBase).consumers, 1) :=
    rectangleDiagram_source hn hh hp pins hpin description hcap i
  constructor
  · rintro ⟨⟨u, j⟩, hu⟩
    induction u using Fin.addCases with
    | left u =>
      exact .inl ⟨_, (incidenceCells_eq_endpoint_iff hn hh hp pins hpin description hcap u j
        q).mp hu⟩
    | right i =>
      fin_cases j
      · have he := P.injective (hu.symm.trans (hsrc i))
        exact .inr ⟨i, congrArg (fun p => p.2.val) he, congrArg (fun p => p.1.val) he⟩
      · exact (endpoint_natAdd_one_ne hn hh hp pins hpin description hcap i q hu).elim
  · rintro (⟨e, he⟩ | ⟨i, h2, h1⟩)
    · obtain ⟨⟨u, j⟩, rfl⟩ := (LinkerWords.endpointOrder _).surjective e
      exact ⟨(Fin.castAdd _ u, j),
        (incidenceCells_eq_endpoint_iff hn hh hp pins hpin description hcap u j q).mpr he⟩
    · refine ⟨(Fin.natAdd _ i, 0), (hsrc i).trans (congrArg P (Prod.ext (Fin.ext ?_)
        (Fin.ext ?_)))⟩
      · exact h1.symm
      · exact h2.symm

private theorem raw_rawCoordinates (ι : PortAssignment C)
    (x : Fin (3 * (a + C.size + o + (orderedConsumers C).length))) :
    ι (rawCoordinates _ x).1 (rawCoordinates _ x).2 = ι.raw C x.val := by
  rw [← PortAssignment.raw_port C ι, rawCoordinates_val]

/-- The two ends of every link carry the same bit exactly when the emitted pair relations
hold. -/
private theorem linkAgree_iff (ι : PortAssignment C) :
    (∀ u q q', (rectangleDiagram C checker processor src n R count hn hh hp pins hpin description
        hcap).endpoint (u, 0) = incidenceCells (by omega) hh ((Nat.le_add_right ..).trans hcap) q →
      (rectangleDiagram C checker processor src n R count hn hh hp pins hpin description
        hcap).endpoint (u, 1) = incidenceCells (by omega) hh ((Nat.le_add_right ..).trans hcap) q' →
      ι q.1 q.2 = ι q'.1 q'.2) ↔
    PairRelations (rectLayout C checker processor src n R)
      (rectMemory C checker processor src n R description) (ι.raw C) := by
  let G := rectLayout C checker processor src n R
  let m := rectMemory C checker processor src n R description
  let T := rectTable C checker processor src n R description
  have hval (e : Fin G.count × Fin 4) :
      ι (rawCoordinates _ (matchedPorts G m T e)).1 (rawCoordinates _ (matchedPorts G m T e)).2 =
        ι.raw C (pairWords G m e.1.val e.2) :=
    raw_rawCoordinates ι (matchedPorts G m T e)
  constructor
  · intro h i
    have key (pair : Fin 2) :
        ι.raw C (pairWords G m i.val (finProdFinEquiv (pair, (0 : Fin 2)))) =
          ι.raw C (pairWords G m i.val (finProdFinEquiv (pair, (1 : Fin 2)))) := by
      let u := (LinkerWords.linkOrder G.count).symm (i, pair)
      have hq := h (Fin.castAdd _ u) _ _
        (endpoint_castAdd hn hh hp pins hpin description hcap u 0)
        (endpoint_castAdd hn hh hp pins hpin description hcap u 1)
      have ends := (hval (LinkerWords.endpointOrder G.count (u, 0))).symm.trans
        (hq.trans (hval (LinkerWords.endpointOrder G.count (u, 1))))
      simpa only [u, endpointOrder_pair] using ends
    exact ⟨key 0, key 1⟩
  · intro h u q q' hq hq'
    induction u using Fin.addCases with
    | left u =>
      have h0 := (incidenceCells_eq_endpoint_iff hn hh hp pins hpin description hcap u 0 q).mp hq
      have h1 := (incidenceCells_eq_endpoint_iff hn hh hp pins hpin description hcap u 1 q').mp
        hq'
      rw [← PortAssignment.raw_port C ι, ← PortAssignment.raw_port C ι, ← h0, ← h1]
      obtain ⟨⟨i, pair⟩, rfl⟩ := (LinkerWords.linkOrder G.count).symm.surjective u
      rw [endpointOrder_pair, endpointOrder_pair]
      fin_cases pair
      · exact (h i).1
      · exact (h i).2
    | right i =>
      exact (endpoint_natAdd_one_ne hn hh hp pins hpin description hcap i q' hq').elim

end Rectangle

section Cells

variable {a o : ℕ} {C : Circuit signature a o} {checker processor : Desc} {src n R : ℕ}
variable (hn : 24 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
  (description : ℕ → ℕ) (hR : (rectangle C checker processor src n R).checkerCount ≤ R)

private theorem rectangleInputCell_eq (i : Fin a) :
    rectangleInputCell C checker processor src n R hn hh hR i =
      incidenceCells hn hh hR (⟨i.val, by have := i.isLt; omega⟩, 0) := rfl

private theorem rectangleOutputCell_eq (j : Fin o) :
    rectangleOutputCell C checker processor src n R hn hh hR j =
      incidenceCells hn hh hR (⟨a + C.size + j.val, by have := j.isLt; omega⟩, 1) := rfl

/-- A packed incidence cell is an exterior site exactly when it is a terminal port of an input
or a gate, or a free exterior input or output cell. -/
private theorem incidenceCells_mem_range_sites_iff (spec : ExteriorSpec a o)
    (q : Fin (a + C.size + o + (orderedConsumers C).length) × Fin 3) :
    incidenceCells hn hh hR q ∈ Set.range (rectangleExteriorSites spec hn hh description hR) ↔
      (∃ w : Fin (a + C.size), rectangleTerminalPorts C checker processor src n R hn hh
        description hR (Fin.castAdd o w) = incidenceCells hn hh hR q) ∨
      (∃ i : Fin a, spec.input i = none ∧ q.2.val = 0 ∧ q.1.val = i.val) ∨
      (∃ j : Fin o, spec.output j = none ∧ q.2.val = 1 ∧ q.1.val = a + C.size + j.val) := by
  let P := incidenceCells (C := C) hn hh hR
  constructor
  · rintro ⟨w | i | j, hx⟩
    · exact .inl ⟨w, hx⟩
    · rw [rectangleExteriorSites, ExteriorSpec.sites_input, rectangleInputCell_eq] at hx
      have hq := P.injective hx
      refine .inr (.inl ⟨i.val, i.property, ?_, ?_⟩) <;> rw [← hq]
      rfl
    · rw [rectangleExteriorSites, ExteriorSpec.sites_output, rectangleOutputCell_eq] at hx
      have hq := P.injective hx
      refine .inr (.inr ⟨j.val, j.property, ?_, ?_⟩) <;> rw [← hq]
      rfl
  · rintro (⟨w, hw⟩ | ⟨i, hi, h2, h1⟩ | ⟨j, hj, h2, h1⟩)
    · exact ⟨.inl w, hw⟩
    · refine ⟨.inr (.inl ⟨i, hi⟩), ?_⟩
      rw [rectangleExteriorSites, ExteriorSpec.sites_input, rectangleInputCell_eq]
      exact congrArg P (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))
    · refine ⟨.inr (.inr ⟨j, hj⟩), ?_⟩
      rw [rectangleExteriorSites, ExteriorSpec.sites_output, rectangleOutputCell_eq]
      exact congrArg P (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))

private theorem rectanglePin_input (spec : ExteriorSpec a o) (i : Fin a) :
    rectanglePin spec hn hh hR (incidenceCells hn hh hR (⟨i.val, by have := i.isLt; omega⟩, 0)) =
      spec.input i :=
  spec.pin_input _ (rectangleInputCell C checker processor src n R hn hh hR).injective i

private theorem rectanglePin_output (spec : ExteriorSpec a o) (j : Fin o) :
    rectanglePin spec hn hh hR
        (incidenceCells hn hh hR (⟨a + C.size + j.val, by have := j.isLt; omega⟩, 1)) =
      spec.output j :=
  spec.pin_output (rectangleOutputCell C checker processor src n R hn hh hR).injective
    (rectangleInputCell_ne_outputCell hn hh hR) j

private theorem rectanglePin_none (spec : ExteriorSpec a o)
    (q : Fin (a + C.size + o + (orderedConsumers C).length) × Fin 3)
    (h0 : q.2.val = 0 → a ≤ q.1.val)
    (h1 : q.2.val = 1 → q.1.val < a + C.size ∨ a + C.size + o ≤ q.1.val) :
    rectanglePin spec hn hh hR (incidenceCells hn hh hR q) = none := by
  apply ExteriorSpec.pin_of_not_mem
  · rintro ⟨i, hi⟩
    rw [rectangleInputCell_eq] at hi
    have hq := (incidenceCells hn hh hR).injective hi
    have := h0 (by rw [← hq]; rfl)
    rw [← hq] at this
    exact absurd i.isLt (by simp only at this; omega)
  · rintro ⟨j, hj⟩
    rw [rectangleOutputCell_eq] at hj
    have hq := (incidenceCells hn hh hR).injective hj
    have hv := h1 (by rw [← hq]; rfl)
    rw [← hq] at hv
    have := j.isLt
    simp only at hv
    omega

private theorem bind_getElem?_map {α β : Type*} (l : List (List α)) (g : α → β) (x j : ℕ) :
    ((l.map (List.map g))[x]?).bind (fun w => w[j]?) = ((l[x]?).bind (fun w => w[j]?)).map g := by
  rw [List.getElem?_map]
  cases l[x]? <;> simp [List.getElem?_map]

/-- The template literal of every incidence cell is `false`. -/
private theorem rectangleLiteral_incidence
    (q : Fin (a + C.size + o + (orderedConsumers C).length) × Fin 3) :
    let J := rectangle C checker processor src n R
    let N := nativeLayout C J.circuitBase
    rectangleLiteral checker processor J.checkerCount N.opcodes N.tags C
      (incidenceCells hn hh hR q) = false := by
  intro J N
  unfold rectangleLiteral
  rw [ite_eq_left (incidenceCells_row hn hh hR q)]
  unfold checkerLiteral
  dsimp only
  have hinc : ((checkerWords checker n (checkerRecords C N.opcodes N.tags))[
      (incidenceCells hn hh hR q).1.val]?).bind
        (fun word => word[(incidenceCells hn hh hR q).2.val]?) =
        some (.inr (3 * q.1.val + q.2.val)) :=
    checkerWords_incidence C checker n N.opcodes N.tags hn hh q.1 q.2
  rw [bind_getElem?_map, hinc]
  rfl

end Cells

section Fixed

variable {a o : ℕ} (C : Circuit signature a o)

/-- The exterior conditions that the verifier diagram imposes on a raw labelling, besides the
pair relations: the unused-port clauses of `ExteriorPins`, and the spec's pins on the input cells
and on the non-stream output cells. -/
private def RectangleFixed (spec : ExteriorSpec a o) {k : ℕ} (pins : Fin k → Fin o)
    (bits : ℕ → Bool) : Prop :=
  ExteriorPins C (fun i => bits (3 * i.val)) bits ∧
    spec.InputPinned (fun i => bits (3 * i.val)) ∧ spec.OutputPinned pins (exteriorValues C bits)

variable {C} {checker processor : Desc} {src n R count : ℕ}
  (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
  (hp : 16 * (eDesc processor).length + 64 ≤ n)
  (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
  (description : ℕ → ℕ)
  (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)

private theorem pin_iff (u : Option Bool) (x : Bool) :
    (u ≠ none → x = u.getD false) ↔ u.getD x = x := by
  cases u <;> simp [eq_comm]

/-- The unlinked cells that are not exterior sites are exactly the unused ports, the pinned
input cells and the pinned non-stream output cells; they read `false` or their pin. -/
private theorem fixed_iff (spec : ExteriorSpec a o) (ι : PortAssignment C) :
    (∀ q, incidenceCells (by omega) hh ((Nat.le_add_right ..).trans hcap) q ∉
        Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
          description hcap).endpoint →
      incidenceCells (by omega) hh ((Nat.le_add_right ..).trans hcap) q ∉
        Set.range (rectangleExteriorSites spec (by omega) hh description
          ((Nat.le_add_right ..).trans hcap)) →
      ι q.1 q.2 = (rectanglePin spec (by omega) hh ((Nat.le_add_right ..).trans hcap)
        (incidenceCells (by omega) hh ((Nat.le_add_right ..).trans hcap) q)).getD
          ((rectangleDiagram C checker processor src n R count hn hh hp pins hpin description
            hcap).literal (incidenceCells (by omega) hh ((Nat.le_add_right ..).trans hcap) q))) ↔
    RectangleFixed C spec pins (ι.raw C) := by
  let D := rectangleDiagram C checker processor src n R count hn hh hp pins hpin description hcap
  have hR : (rectangle C checker processor src n R).checkerCount ≤ R :=
    (Nat.le_add_right ..).trans hcap
  have hn24 : 24 ≤ n := by omega
  let V := Fin (a + C.size + o + (orderedConsumers C).length)
  let P := incidenceCells (C := C) hn24 hh hR
  let G := rectLayout C checker processor src n R
  let m := rectMemory C checker processor src n R description
  let terminals := rectangleTerminalPorts C checker processor src n R hn24 hh description hR
  let S := rectangleExteriorSites spec hn24 hh description hR
  have hlit (q) : D.literal (P q) = false := rectangleLiteral_incidence hn24 hh hR q
  have hlink (q : V × Fin 3) :
      P q ∈ Set.range D.endpoint ↔
        (∃ e : Fin G.count × Fin 4, pairWords G m e.1.val e.2 = 3 * q.1.val + q.2.val) ∨
          ∃ i, q.2.val = 1 ∧ q.1.val = a + C.size + (pins i).val :=
    incidenceCells_mem_range_endpoint_iff hn hh hp pins hpin description hcap q
  have hsite (q : V × Fin 3) :
      P q ∈ Set.range S ↔
        (∃ w : Fin (a + C.size), terminals (Fin.castAdd o w) = P q) ∨
        (∃ i : Fin a, spec.input i = none ∧ q.2.val = 0 ∧ q.1.val = i.val) ∨
        (∃ j : Fin o, spec.output j = none ∧ q.2.val = 1 ∧ q.1.val = a + C.size + j.val) :=
    incidenceCells_mem_range_sites_iff (C := C) hn24 hh description hR spec q
  have howner (c : CircuitConsumer C) (q : V × Fin 3)
      (hq : circuitOwner C c = 3 * q.1.val + q.2.val) : P q ∈ Set.range D.endpoint := by
    refine (hlink q).mpr (.inl ⟨((consumerOrder C).symm c, 3), ?_⟩)
    rw [← hq]
    change m (G.useBase + 2 * ((consumerOrder C).symm c).val + 1) = circuitOwner C c
    have := (circuitConsumerMemory_pair C G (consumerOrder C)
      (consumersAfterRows C (nativeLayout C (rectangle C checker processor src n R).circuitBase)
        description) ((consumerOrder C).symm c)).2
    exact this.trans (congrArg (circuitOwner C) ((consumerOrder C).apply_symm_apply c))
  let input (i : Fin a) : V := ⟨i.val, by have := i.isLt; omega⟩
  let gate (g : Fin C.size) : V := ⟨a + g.val, by have := g.isLt; omega⟩
  let output (j : Fin o) : V := ⟨a + C.size + j.val, by have := j.isLt; omega⟩
  let check (v : V) (k : Fin 3) :=
    P (v, k) ∉ Set.range D.endpoint → P (v, k) ∉ Set.range S →
      ι.raw C (3 * v.val + k.val) = (rectanglePin spec hn24 hh hR (P (v, k))).getD false
  have sites (v : V) (k : Fin 3) (hk : k.val < 2) :
      P (v, k) ∈ Set.range S ↔
        (∃ i : Fin a, spec.input i = none ∧ k.val = 0 ∧ v.val = i.val) ∨
        (∃ j : Fin o, spec.output j = none ∧ k.val = 1 ∧ v.val = a + C.size + j.val) := by
    rw [hsite, or_iff_right]
    rintro ⟨w, hw⟩
    obtain ⟨u, hu⟩ := packedTerminalFanoutPorts_third G m checker n hn24 hh (Fin.castAdd o w)
    have hport : terminals (Fin.castAdd o w) = P (u, 2) := congrArg (liftSlots hR) hu
    have he : (2 : Fin 3) = k := congrArg Prod.snd (P.injective (hport.symm.trans hw))
    subst k
    exact (by decide : ¬ (2 : Fin 3).val < 2) hk
  -- On ordinary vertices, every unowned and unpinned argument port reads false.
  have unused (v : V) (k : Fin 3) (hk : k.val < 2) (hv : v.val < a + C.size)
      (h0 : k.val = 0 → a ≤ v.val) (free : ∀ c, circuitOwner C c ≠ 3 * v.val + k.val) :
      check v k ↔ ι.raw C (3 * v.val + k.val) = false := by
    have hl : P (v, k) ∉ Set.range D.endpoint := by
      rw [hlink]
      rintro (⟨e, he⟩ | ⟨i, _, h1⟩)
      · have cases : pairWords G m e.1.val e.2 % 3 = 2 ∨
            3 * (a + C.size + o) ≤ pairWords G m e.1.val e.2 ∨
            ∃ c : CircuitConsumer C, pairWords G m e.1.val e.2 = circuitOwner C c :=
          pairWords_cases C _ _ e
        dsimp only at he
        rcases cases with h | h | ⟨c, hc⟩
        · omega
        · omega
        · exact free c (hc ▸ he)
      · dsimp only at h1
        omega
    have hs : P (v, k) ∉ Set.range S := by
      rw [sites v k hk]
      rintro (⟨i, _, h, hi⟩ | ⟨j, _, _, hj⟩)
      · exact i.isLt.not_ge (hi ▸ h0 h)
      · omega
    have hcell : rectanglePin spec hn24 hh hR (P (v, k)) = none :=
      rectanglePin_none hn24 hh hR spec (v, k) h0 (fun _ => .inl hv)
    simp only [check, hl, hs, hcell, Option.getD_none, not_false_eq_true, true_implies]
  have inputUnused (i : Fin a) :
      check (input i) 1 ↔ ι.raw C (3 * i.val + 1) = false := by
    apply unused (input i) 1 (by decide) (i.isLt.trans_le (Nat.le_add_right ..)) (by simp)
    intro c
    change circuitOwner C c ≠ 3 * i.val + 1
    rcases circuitOwner_cases C c with ⟨g, j, hj, hc⟩ | ⟨j, hc⟩ <;> omega
  have gateCheck (g : Fin C.size) (j : Fin 2) :
      check (gate g) j.castSucc ↔ (signature.Arity (C.program.lines g).op ≤ j.val →
        ι.raw C (3 * (a + g.val) + j.val) = false) := by
    by_cases hj : j.val < signature.Arity (C.program.lines g).op
    · have hl := howner (.inl ⟨g, ⟨j.val, hj⟩⟩) (gate g, j.castSucc) rfl
      exact iff_of_true (fun h => (h hl).elim) (fun h => (hj.not_ge h).elim)
    rw [imp_iff_right (Nat.le_of_not_lt hj)]
    apply unused _ _ j.isLt (Nat.add_lt_add_left g.isLt a) (fun _ => Nat.le_add_right ..)
    intro c
    change circuitOwner C c ≠ 3 * (a + g.val) + j.val
    rcases circuitOwner_cases C c with ⟨g', k, hk, hc⟩ | ⟨i, hc⟩
    · intro he
      have hk2 := hk.trans_le (arity_le_two (C.program.lines g').op)
      have hgg : g' = g := Fin.ext (by omega)
      subst g'
      omega
    · omega
  -- Free boundary cells are exterior sites. The remaining ones carry their pins.
  have inputPin (i : Fin a) :
      check (input i) 0 ↔ (spec.input i).getD (ι.raw C (3 * i.val)) = ι.raw C (3 * i.val) := by
    have hl : P (input i, 0) ∉ Set.range D.endpoint :=
      rectangleInputCell_not_linked hn hh hp pins hpin description hcap i
    have hs : P (input i, 0) ∈ Set.range S ↔ spec.input i = none := by
      rw [sites _ _ (by decide)]
      simp [input, ← Fin.ext_iff]
    have hcell : rectanglePin spec hn24 hh hR (P (input i, 0)) = spec.input i :=
      rectanglePin_input hn24 hh hR spec i
    simp only [check, hl, hs, hcell, not_false_eq_true, true_implies]
    exact pin_iff _ _
  have outputPin (j : Fin o) :
      check (output j) 1 ↔ ((∀ i, pins i ≠ j) →
        (spec.output j).getD (exteriorValues C (ι.raw C) j) = exteriorValues C (ι.raw C) j) := by
    by_cases hst : ∃ i, pins i = j
    · obtain ⟨i, rfl⟩ := hst
      have hl := (hlink (output (pins i), 1)).mpr (.inr ⟨i, rfl, rfl⟩)
      exact iff_of_true (fun h => (h hl).elim) (fun h => (h i rfl).elim)
    have hl : P (output j, 1) ∉ Set.range D.endpoint :=
      rectangleOutputCell_not_linked hn hh hp pins hpin description hcap j hst
    have hs : P (output j, 1) ∈ Set.range S ↔ spec.output j = none := by
      rw [sites _ _ (by decide)]
      simp [output, ← Fin.ext_iff]
    have hcell : rectanglePin spec hn24 hh hR (P (output j, 1)) = spec.output j :=
      rectanglePin_output hn24 hh hR spec j
    push Not at hst
    rw [imp_iff_right hst]
    simp only [check, hl, hs, hcell, not_false_eq_true, true_implies]
    exact pin_iff _ _
  -- Among unlinked third ports, the output terminals are the only ones fixed to false.
  have third : (∀ v, check v 2) ↔ ∀ j : Fin o, ι.raw C (3 * (a + C.size + j.val) + 2) = false := by
    have hterm (j : Fin o) : terminals (Fin.natAdd (a + C.size) j) = P (output j, 2) := by
      have hu : upstream G m (a + C.size + j.val) G.count = 3 * (a + C.size + j.val) + 2 :=
        upstream_output C _ _ j
      exact congrArg (liftSlots hR) (congrArg (packedIncidenceSlot checker n _ hn24 hh)
        ((rawCoordinates_eq_iff _ _).mpr hu))
    have pin (v : V) : rectanglePin spec hn24 hh hR (P (v, 2)) = none :=
      rectanglePin_none hn24 hh hR spec (v, 2) (by simp) (by simp)
    constructor
    · intro h j
      have hl : P (output j, 2) ∉ Set.range D.endpoint := by
        rw [← hterm]
        exact rectangleTerminalPorts_not_linked C checker processor src n R count hn hh hp pins
          hpin description hcap _
      have hs : P (output j, 2) ∉ Set.range S := by
        rw [hsite]
        rintro (⟨w, hw⟩ | ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩)
        · exact Fin.castAdd_ne_natAdd w j (terminals.injective (hw.trans (hterm j).symm))
        · simp at he
        · simp at he
      have eq := h (output j) hl hs
      rw [pin] at eq
      exact eq
    · intro h v hl hs
      rw [pin, Option.getD_none]
      obtain ⟨w, hw, _⟩ :=
        (rectangleDiagram_unmatched_third_iff C checker processor src n R count hn hh hp
          pins hpin description hcap v).mp hl
      induction w using Fin.addCases with
      | left w => exact (hs ((hsite (v, 2)).mpr (.inl ⟨w, hw⟩))).elim
      | right j =>
        have hv : output j = v := congrArg Prod.fst (P.injective ((hterm j).symm.trans hw))
        rw [← hv]
        exact h j
  suffices (∀ v k, check v k) ↔ RectangleFixed C spec pins (ι.raw C) by
    rw [← this, Prod.forall]
    refine forall_congr' fun v => forall_congr' fun k => ?_
    change (P (v, k) ∉ Set.range D.endpoint → P (v, k) ∉ Set.range S →
      ι v k = (rectanglePin spec hn24 hh hR (P (v, k))).getD (D.literal (P (v, k)))) ↔ check v k
    rw [hlit]
    unfold check
    rw [PortAssignment.raw_port]
  constructor
  · intro h
    exact ⟨⟨fun _ => rfl, fun i => (inputUnused i).mp (h _ _),
      fun g j => (gateCheck g j).mp (h _ _), third.mp (fun v => h v 2)⟩,
      fun i => (inputPin i).mp (h _ _), fun j => (outputPin j).mp (h _ _)⟩
  · rintro ⟨⟨_, h1, h2, h3⟩, h4, h5⟩ v k
    refine Fin.lastCases (third.mpr h3 v) (fun j => ?_) k
    induction v using Fin.addCases with
    | left v =>
      induction v using Fin.addCases with
      | left v =>
        induction v using Fin.addCases with
        | left i =>
          fin_cases j
          · exact (inputPin i).mpr (h4 i)
          · exact (inputUnused i).mpr (h1 i)
        | right g => exact (gateCheck g j).mpr (h2 g j)
      | right i =>
        fin_cases j
        · exact fun hl => (hl (howner (.inr i) (output i, 0) rfl)).elim
        · exact (outputPin i).mpr (h5 i)
    | right i =>
      fin_cases j
      · exact fun hl => (hl ((hlink _).mpr (.inl ⟨(i, 1), rfl⟩))).elim
      · exact fun hl => (hl ((hlink _).mpr (.inl ⟨(i, 2), rfl⟩))).elim

end Fixed

section Sum

variable {a o : ℕ} {C : Circuit signature a o} {checker processor : Desc} {src n R count : ℕ}

open scoped Classical in
/-- Summing a function of the port labelling over the exterior and link bits of the verifier
diagram is summing it over the labellings that satisfy the pair relations and the exterior
conditions. -/
private theorem sum_verifierPorts (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (hfree : ∀ j, spec.output j = none → j ∉ Set.range pins) (f : PortAssignment C → ℤ) :
    ∑ τ, ∑ β, f (verifierPorts spec hn hh hp pins hpin description hcap τ β) =
      ∑ ι : PortAssignment C, if PairRelations (rectLayout C checker processor src n R)
          (rectMemory C checker processor src n R description) (ι.raw C) ∧
          RectangleFixed C spec pins (ι.raw C) then f ι else 0 := by
  have hR : (rectangle C checker processor src n R).checkerCount ≤ R :=
    (Nat.le_add_right ..).trans hcap
  have hn24 : 24 ≤ n := by omega
  let D := rectangleDiagram C checker processor src n R count hn hh hp pins hpin description hcap
  let P := incidenceCells (C := C) hn24 hh hR
  let S := rectangleExteriorSites spec hn24 hh description hR
  let sites := (Fintype.equivFin (spec.Site (a + C.size))).symm.toEmbedding.trans S
  have hrange : Set.range sites = Set.range S :=
    (Fintype.equivFin _).symm.surjective.range_comp S
  have hsrc (u) : D.endpoint (u, 0) ∈ Set.range P := by
    induction u using Fin.addCases with
    | left u => exact ⟨_, (endpoint_castAdd hn hh hp pins hpin description hcap u 0).symm⟩
    | right i => exact ⟨_, (rectangleDiagram_source hn hh hp pins hpin description hcap i).symm⟩
  have hsite (x) : sites x ∈ Set.range P := by
    obtain ⟨q, hq⟩ := rectangleExteriorSites_incidence spec hn24 hh description hR
      ((Fintype.equivFin _).symm x)
    exact ⟨q, hq.symm⟩
  have hfree' (x) : sites x ∉ Set.range D.endpoint :=
    rectangleExteriorSites_not_linked spec hn hh hp pins hpin description hcap hfree _
  refine (sum_assignedCellBits D (rectanglePin spec hn24 hh hR) sites P hsrc hsite hfree' f).trans
    (Finset.sum_congr rfl fun ι _ => if_congr ?_ rfl rfl)
  unfold CellsAdmissible
  rw [hrange]
  exact and_congr (linkAgree_iff hn hh hp pins hpin description hcap ι)
    (fixed_iff hn hh hp pins hpin description hcap spec ι)

end Sum

section Contraction

variable {a o : ℕ}

open scoped Classical in
/-- Summing the packed graph contraction over the inputs that agree with the spec's input pins
is summing its summand over the port labellings whose port-zero input bits agree with them. -/
private theorem sum_inputPinned_packedGraphContraction (C : Circuit signature a o)
    (spec : ExteriorSpec a o) (program : Desc) (width base gateSource tagBase : ℕ)
    (rest : ℕ → ℕ) (value : BitString o → ℤ) :
    ∑ x : BitString a, (if spec.InputPinned x then
        packedGraphContraction C program width base gateSource tagBase rest x value else 0) =
      ∑ ι : PortAssignment C,
        if PairRelations (consumerLayout C base)
            (circuitConsumerMemory C (consumerLayout C base) (consumerOrder C) rest) (ι.raw C) ∧
            ExteriorPins C (fun i => ι.raw C (3 * i.val)) (ι.raw C) ∧
            spec.InputPinned (fun i => ι.raw C (3 * i.val)) then
          ((checkerWords program width (checkerRecords C gateSource tagBase)).map
            (fun word => Signed.universalCount (word.map (Sum.elim id (ι.raw C))))).prod *
              value (exteriorValues C (ι.raw C))
        else 0 := by
  unfold packedGraphContraction
  dsimp only
  simp only [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Finset.sum_eq_single_of_mem (fun i => ι.raw C (3 * i.val)) (Finset.mem_univ _)]
  · rw [← ite_and]
    exact if_congr (and_comm.trans and_assoc) rfl rfl
  · intro x _ hx
    rw [← ite_and]
    exact ite_eq_right fun h => hx (funext fun i => (h.2.2.pinned i).symm)

end Contraction

section Main

variable {a o : ℕ} {C : Circuit signature a o} {checker processor : Desc} {src n R count : ℕ}

/-- **The verifier diagram contracts to the packed graph contraction.** Fix a spec that leaves
no stream output free. Summing the signed contraction of the verifier diagram over its
exterior bits gives the packed graph contraction of the circuit, summed over the inputs that
agree with the spec's input pins. The exterior weight is the product of the private processor
words on the stream outputs and of the blank processor rows; it vanishes unless the non-stream
outputs agree with the spec's output pins.

The port labelling read off the diagram (`verifierPorts`) is a bijection from the exterior and
link bits onto the labellings with the emitted pair relations, the unused-port clauses of
`ExteriorPins` and the spec's pins. Every exterior bit is a site that the labelling reads, and
every link bit is read at the first end of its link, a packed incidence cell. -/
theorem sum_verifierDiagram_signedContraction (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount + count ≤ R)
    (hfree : ∀ j, spec.output j = none → j ∉ Set.range pins) :
    let J := rectangle C checker processor src n R
    let N := nativeLayout C J.circuitBase
    let after := (ConsumerIngress.afterRows (C.size + o)
      (ConsumerIngress.initial N.rows N.consumers a (C.size + o) description)).mem
    ∑ τ, Circuits.Arithmetic.ParseTable.signedContraction
        (LinkerWords.word (verifierDiagram spec hn hh hp pins hpin description hcap τ)) =
      ∑ x : BitString a, if spec.InputPinned x then
        packedGraphContraction C checker n N.consumers N.opcodes N.tags after x fun out =>
          if spec.OutputPinned pins out then
            (∏ c : Fin count, Signed.universalCount (processorWord processor n
              (List.ofFn fun b : Fin (n / 8) => out (pins (finProdFinEquiv (c, b)))))) *
              Signed.universalCount (processorWord processor n (List.replicate (n / 8) false)) ^
                (R - (J.checkerCount + count))
          else 0
      else 0 := by
  intro J N after
  rw [sum_inputPinned_packedGraphContraction]
  let K (ι : PortAssignment C) : ℤ :=
    ((checkerWords checker n (checkerRecords C N.opcodes N.tags)).map
      (fun word => Signed.universalCount (word.map (Sum.elim id (ι.raw C))))).prod
  let V (out : BitString o) : ℤ :=
    (∏ c : Fin count, Signed.universalCount (processorWord processor n
      (List.ofFn fun b : Fin (n / 8) => out (pins (finProdFinEquiv (c, b)))))) *
      Signed.universalCount (processorWord processor n (List.replicate (n / 8) false)) ^
        (R - (J.checkerCount + count))
  refine Eq.trans ?_ ((sum_verifierPorts spec hn hh hp pins hpin description hcap hfree
    fun ι => K ι * V (exteriorValues C (ι.raw C))).trans ?_)
  · refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun β _ => ?_
    rw [prod_verifierDiagram_rows spec hn hh hp pins hpin description hcap τ β, mul_assoc]
  · classical
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [mul_ite, mul_zero, ← ite_and]
    refine if_congr ?_ rfl rfl
    simp only [RectangleFixed, and_assoc]
    rfl

/-- `sum_verifierDiagram_signedContraction` when the private chunks carry the stream bits of
`streamProcessorWeight` and the blank processor word counts one. This is the case of the
augmented public graph, with `spec := augmentedExteriorSpec w n t s`,
`pins := augmentedReadOutputIndex r (w + 1) n t` and `hfree` from
`augmentedExteriorSpec_output_not_stream`. -/
theorem sum_verifierDiagram_signedContraction_stream (spec : ExteriorSpec a o) (w t : ℕ)
    (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (processorCount w n t * (n / 8)) → Fin o)
    (hpin : Function.Injective pins) (description : ℕ → ℕ)
    (hcap : (rectangle C checker processor src n R).checkerCount +
      processorCount w n t ≤ R)
    (hfree : ∀ j, spec.output j = none → j ∉ Set.range pins)
    (hblank : Signed.universalCount
      (processorWord processor n (List.replicate (n / 8) false)) = 1) :
    let N := nativeLayout C (rectangle C checker processor src n R).circuitBase
    let after := (ConsumerIngress.afterRows (C.size + o)
      (ConsumerIngress.initial N.rows N.consumers a (C.size + o) description)).mem
    ∑ τ, Circuits.Arithmetic.ParseTable.signedContraction
        (LinkerWords.word (verifierDiagram spec hn hh hp pins hpin description hcap τ)) =
      ∑ x : BitString a, if spec.InputPinned x then
        packedGraphContraction C checker n N.consumers N.opcodes N.tags after x fun out =>
          if spec.OutputPinned pins out then
            PublicCount.streamProcessorWeight processor w n t (out ∘ pins)
          else 0
      else 0 := by
  intro N after
  rw [sum_verifierDiagram_signedContraction spec hn hh hp pins hpin description hcap hfree]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine congrArg (ite _ · _) (congrArg (packedGraphContraction C checker n N.consumers
    N.opcodes N.tags after x) (funext fun out => congrArg (ite _ · _) ?_))
  rw [hblank, one_pow, mul_one, streamProcessorWeight_eq_prod]
  simp only [Function.comp_apply]

end Main

end Cslib.WordRAM.Probe.NativeTraceCheck

end
