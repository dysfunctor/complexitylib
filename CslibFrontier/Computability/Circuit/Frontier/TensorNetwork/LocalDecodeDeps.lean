/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IterationHaloBits
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeLeaves

/-!
# The dependencies of the widths of a shrinking history

A selected shrinking summand computes the width of every numbered arc after every step
(`NativeOwnerSchedule.SelectedShrinks.widthAt`). The width of an output arc of a step is fixed by
the demand and the payload row of the motif owning its slot
(`ShrinkVertexStep.outputWidth_eq_of_choice`, `Geometry.BundleOrder.demandAt_congr`,
`ShrinkVertexStep.choice_val_eq_of_row`). Its *dependencies* are the stage quantities
(`ShrinkVertexHistory.StageQuantity`) these are read from: the input widths of the darts and the
columns of the descriptor rows that the step reads for that arc alone
(`ShrinkVertexStep.NeedDart`, `ShrinkVertexStep.NeedMotif`), that is, the demand darts and the
row of the motif owning its slot.

For terminal arcs `W` and terminal positions `X`, the widths of the width halo
(`ShrinkVertexHistory.need`) at every level form a list (`ShrinkVertexHistory.widthList`). The
dependencies of a listed width are listed at an earlier level or lie in the row halo
(`ShrinkVertexHistory.rows`). The keys of every leaf of a selected summand at a position of `X`
whose half-wires lie in `W` (`NativeOwnerSchedule.SelectedShrinks.keysAt`) are listed in the same
way.

## Main definitions

* `ShrinkVertexHistory.stepDeps`, `ShrinkVertexHistory.depsAt`: the dependencies of a width.
* `ShrinkVertexHistory.widthList`: the widths of the width halo, with their levels.
* `ShrinkVertexHistory.HaloListed`: a stage quantity listed in the halo.

## Main results

* `ShrinkVertexHistory.depsAt_listed`: the dependencies of a listed width are listed at an earlier
  level, or lie in the row halo.
* `NativeOwnerSchedule.SelectedShrinks.keysAt_listed`: the keys of a selected shrinking summand at
  a position of `X` whose half-wires lie in `W` are listed.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe Geometry SixPartyLayout ShrinkVertexStep

/-! ### Numbered arcs -/

private theorem arcNumber_mem_arcNums {n d r : ℕ} {S : Set (Arc n d r)} {a : Arc n d r}
    (h : a ∈ S) : (arcNumber n d r a : ℕ) ∈ arcNums S :=
  mem_arcNums.mpr ⟨a, h, rfl⟩

/-- A number of a set of arcs decodes to an arc of the set. -/
theorem decodeArc_of_mem_arcNums {n d r : ℕ} {S : Set (Arc n d r)} {i : ℕ}
    (h : i ∈ arcNums S) : ∃ a ∈ S, decodeArc n d r i = some a := by
  obtain ⟨a, ha, rfl⟩ := mem_arcNums.mp h
  exact ⟨a, ha, decodeArc_arcNumber a⟩

/-! ### Dependencies of a shrinking history -/

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} {step : ShrinkVertexStep A B}
  {W W' : Set (Arc (n * 2 ^ tagBits (2 ^ j)) out r)}
  {X X' : Set (Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)}

private theorem needMotif_mono (hW : W ⊆ W') (hX : X ⊆ X') {m : step.geometry.Motif}
    (h : step.NeedMotif W X m) : step.NeedMotif W' X' m :=
  h.imp (fun ⟨y, hy, hs⟩ => ⟨y, hX hy, hs⟩) fun ⟨b, hb, hs⟩ => ⟨b, hW hb, hs⟩

private theorem needDart_mono (hW : W ⊆ W') (hX : X ⊆ X') {e}
    (h : step.NeedDart W X e) : step.NeedDart W' X' e :=
  h.imp (fun ⟨y, hy, hs⟩ => ⟨y, hX hy, hs⟩) fun ⟨m, hm, hd⟩ => ⟨m, needMotif_mono hW hX hm, hd⟩

end ShrinkVertexStep

namespace ShrinkVertexHistory

variable {port suffix : ℕ}

open Classical in
/-- **The dependencies of an output width of a step**: for the output arc numbered `a`, the input
widths of the darts and the eight columns of the rows that the step reads for that arc alone,
namely the demand darts and the row of the motif owning its slot. None out of range. -/
noncomputable def stepDeps {n j : ℕ} {js : List ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
    (step : ShrinkVertexStep A B) (a : ℕ) : List (StageQuantity port suffix (j :: js) n) :=
  match decodeArc _ _ _ a with
  | none => []
  | some b => stepInputs {a' | step.NeedDart {b} ∅ (step.inputNumbering.edges a')}
      fun i => step.NeedMotif {b} ∅ (step.motifAt i)

/-- **The dependencies of a width** after `s` steps of a shrinking history: those of its step at
`s = 1`, lifted from the remaining levels later, and none for the input widths. -/
noncomputable def depsAt : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A C → ℕ → ℕ → List (StageQuantity port suffix js n)
  | _, _, _, _, .nil _, _, _ => []
  | _ :: _, _, _, _, .cons _ _, 0, _ => []
  | _ :: _, _, _, _, .cons step _, 1, a => stepDeps step a
  | _ :: _, _, _, _, .cons _ rest, s + 2, a => (depsAt rest (s + 1) a).map StageQuantity.lift

/-- **The widths of the width halo** of a shrinking history, as pairs of a level and an arc
number: the arcs of `need` at every level, and the arcs of `W` at the last level. -/
noncomputable def widthList : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A C →
    Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)) →
    Set (Fin (beforeRefresh js n) × BitString (port + suffix)) → List (ℕ × ℕ)
  | _, _, _, _, .nil _, W, _ => (arcNums W).map ((0, ·))
  | _, _, _, _, .cons step rest, W, X =>
    (arcNums ((ShrinkVertexHistory.cons step rest).need W X)).map ((0, ·)) ++
      (widthList rest W X).map fun p => (p.1 + 1, p.2)

/-- The widths listed at the first level are the arcs of the width halo. -/
theorem mem_widthList_zero : ∀ {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C)
    {W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix))}
    {X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))} {a : ℕ},
    (0, a) ∈ hist.widthList W X ↔ a ∈ arcNums (hist.need W X)
  | _, _, _, _, .nil _, _, _, _ => by
    simp only [widthList, List.mem_map, Prod.mk.injEq, true_and, exists_eq_right, need]
    exact Iff.rfl
  | _ :: _, _, _, _, .cons _ _, _, _, _ => by simp [widthList]

/-- The widths listed at the last level are the arcs of `W`. -/
theorem mem_widthList_length : ∀ {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C)
    {W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix))}
    {X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))} {a : ℕ},
    (js.length, a) ∈ hist.widthList W X ↔ a ∈ arcNums W
  | _, _, _, _, .nil _, _, _, _ => by simp [widthList]
  | _ :: _, _, _, _, .cons _ rest, _, _, _ => by
    simp only [widthList, List.mem_append, List.mem_map, Prod.mk.injEq]
    refine ⟨?_, fun h => Or.inr ⟨_, (mem_widthList_length rest).mpr h, rfl, rfl⟩⟩
    rintro (⟨_, _, h, -⟩ | ⟨⟨_, _⟩, hp, h, rfl⟩)
    · simp at h
    · cases Nat.succ.inj h; exact (mem_widthList_length rest).mp hp

/-- **A listed stage quantity**: a width of the width halo, or a column of a row of the row
halo, for the terminal arcs `W` and positions `X`. -/
def HaloListed {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C)
    (W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)))
    (X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))) :
    StageQuantity port suffix js n → Prop
  | .inl p => p ∈ hist.widthList W X
  | .inr p => p.1 ∈ hist.rows W X

/-- **The dependencies of a listed width are listed.** A width dependency is listed at an
earlier level, and a row dependency lies in the row halo. -/
theorem depsAt_listed : ∀ {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C)
    {W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix))}
    {X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))} {s a : ℕ},
    (s, a) ∈ hist.widthList W X → ∀ q ∈ hist.depsAt s a,
      hist.HaloListed W X q ∧ ∀ p, q = .inl p → p.1 < s
  | _, _, _, _, .nil _, _, _, _, _, _, _, hq => by simp [depsAt] at hq
  | _ :: _, _, _, _, .cons step rest, W, X, s, a, h, q, hq => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨_, _, ⟨⟩⟩ := List.mem_map.mp h; simp [depsAt] at hq
    obtain ⟨⟨s₀, a₀⟩, hp, ⟨⟩⟩ := List.mem_map.mp h
    rcases s₀ with _ | s₀
    · obtain ⟨b, hb, hd⟩ := decodeArc_of_mem_arcNums ((rest.mem_widthList_zero).mp hp)
      have hW : ({b} : Set _) ⊆ rest.need W X := Set.singleton_subset_iff.mpr hb
      revert q; simp only [depsAt, stepDeps, hd, forall_stepInputs]
      exact ⟨fun _ ha => ⟨List.mem_append_left _ (List.mem_map_of_mem
            (arcNumber_mem_arcNums (needDart_mono hW (Set.empty_subset _) ha))),
          by rintro _ ⟨⟩; exact Nat.zero_lt_one⟩,
        fun i hi _ => ⟨Or.inl ⟨_, ⟨step.motifAt i, needMotif_mono hW (Set.empty_subset _) hi,
          by simp⟩, rfl⟩, fun _ h => nomatch h⟩⟩
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      obtain ⟨hl, hlt⟩ := depsAt_listed rest hp q' hq'
      rcases q' with ⟨_, _⟩ | ⟨i, _⟩
      · exact ⟨List.mem_append_right _ (List.mem_map_of_mem hl),
          by rintro _ ⟨⟩; exact Nat.succ_lt_succ (hlt _ rfl)⟩
      · exact ⟨Or.inr ⟨i, hl, rfl⟩, fun _ h => nomatch h⟩

/-- The step keys at a position placed into `X` are listed. -/
private theorem haloListed_stepKeys {n j : ℕ} {js : List ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
    {step : ShrinkVertexStep A B} {rest : ShrinkVertexHistory port suffix js B C}
    {W : Set (Arc (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix))}
    {X : Set (Fin (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) × BitString (port + suffix))}
    {u : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString (laneBits port suffix js)}
    (hu : rest.place u ∈ X) {q : StageQuantity port suffix (j :: js) n}
    (hq : q ∈ stepKeys step u) : (ShrinkVertexHistory.cons step rest).HaloListed W X q := by
  classical
  have hX : ({u} : Set _) ⊆ {y | rest.place y ∈ X} := Set.singleton_subset_iff.mpr hu
  revert q
  rw [stepKeys, forall_stepInputs]
  exact ⟨fun _ ha => List.mem_append_left _ (List.mem_map_of_mem
      (arcNumber_mem_arcNums (needDart_mono (Set.empty_subset _) hX ha))),
    fun i hi _ => Or.inl ⟨i, ⟨step.motifAt i, needMotif_mono (Set.empty_subset _) hX hi,
      by simp⟩, rfl⟩⟩

end ShrinkVertexHistory

/-! ### Widths and keys of a selected shrinking summand -/

namespace NativeOwnerSchedule.SelectedShrinks

open ShrinkVertexHistory PreparedContraction

variable {K : Type} [CommSemiring K] {S : ShrinkGrid K} {port suffix : ℕ}
  {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
  {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
  {words : PayloadTape (guessRows port suffix js n)}

/-- Before any step, the widths are those of the input. -/
theorem widthAt_zero (sel : SelectedShrinks S port suffix hist N M words) (a : ℕ) :
    sel.widthAt 0 a = widthNum N a := by
  cases sel <;> rfl

/-- After every step, the widths are those of the output. -/
theorem widthAt_length (sel : SelectedShrinks S port suffix hist N M words) (a : ℕ) :
    sel.widthAt js.length a = widthNum M a := by
  induction sel with
  | nil N words => rfl
  | cons term order layout grid stored later ih => exact ih

/-- **The keys of a selected shrinking summand are listed.** At a terminal position `v` of `X`
whose half-wires lie in `W`, every key of every leaf, for any scalar list, is a listed quantity
of the halo of `W` and `X`. The half-wires are needed for the keys of the identity stage at the
end of the history. -/
theorem keysAt_listed {k : ℕ} {scalar : Fin k → K} (orders : StageOrders)
    (sel : SelectedShrinks S port suffix hist N M words)
    (old : RecordFamily (NumberedPosition n (laneBits port suffix js))) (ord : AddrOrder old)
    {W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix))}
    {X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))}
    {v : NumberedPosition (beforeRefresh js n) (port + suffix)}
    (hW : ∀ s, C.halfArc v s ∈ W) (hv : v ∈ X) (p : List ℕ) {q : StageQuantity port suffix js n}
    (hq : q ∈ sel.keysAt orders scalar old ord v p) : hist.HaloListed W X q := by
  induction sel generalizing p with
  | nil =>
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    exact List.mem_map_of_mem (arcNumber_mem_arcNums (hW _))
  | @cons n j js A B C step rest N M words term order layout grid stored later ih =>
    rcases p with _ | ⟨_ | i, p⟩
    · exact absurd hq List.not_mem_nil
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      have h := ih (step.terminalRecords old) _ hW hv p hq'
      rcases q' with ⟨s, a⟩ | ⟨i, c⟩
      · exact List.mem_append_right _ (List.mem_map_of_mem (f := fun p => (p.1 + 1, p.2)) h)
      · exact Or.inr ⟨i, h, rfl⟩
    · let ub (b : (later.prepared (step.terminalRecords old)).ScalarBank v scalar) :=
        later.bundle orders (step.terminalRecords old) (step.addrOrder (orders.shrink step) ord) v b
      change q ∈ ScalarBank.withBank (fun b => if h : i < (ub b).data.recipe.oldOut.length then
        stepKeys step ((ub b).owners.symm ⟨i, h⟩).val else []) [] at hq
      unfold ScalarBank.withBank at hq
      split at hq
      · beta_reduce at hq
        split at hq
        · rename_i hb hi
          exact haloListed_stepKeys ((congrArg (· ∈ X)
            ((ub (Classical.choice hb)).owners.symm ⟨i, hi⟩).property).mpr hv) hq
        · exact absurd hq List.not_mem_nil
      · exact absurd hq List.not_mem_nil

end NativeOwnerSchedule.SelectedShrinks

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
