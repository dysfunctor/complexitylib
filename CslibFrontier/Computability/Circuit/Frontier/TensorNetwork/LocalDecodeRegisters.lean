/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeWidths

/-!
# The halo quantities of a decoded summand, from a register program

Fix a weighted family of placement histories whose summands carry fixed-grid certificates, as in
`VertexIteration.agreeAt_of_decoded`. For layout bits `lam` and a terminal position `x`, the
register program `BlockTables.regProg` has one register per halo quantity of the placement
history with layout bits `lam`, in the sorted order of `VertexIteration.quantities`:

* a halo word is read from its positions in the union halo (`BlockTables.wordPos`);
* a width is looked up, keyed by the registers of its dependencies, in the table of its realized
  values over all decoded summands with layout bits `lam` (`Recipe.realized`).

The program depends only on the family, `lam` and `x`. On the guess tape of any decoded summand
with layout bits `lam`, restricted to the union halo, every register holds the value of its
quantity in the selection of that summand (`BlockTables.runRegs_regProg`): the tables answer
every realized key because a width is determined by its dependencies
(`SelectedBlocks.value_congr`), and every dependency is computed before the width.

## Main definitions

* `BlockTables.layoutQuantities`, `BlockTables.layoutDeps`: the quantities and dependencies of
  the placement history with given layout bits.
* `BlockTables.decodedSelection`: the selection of a summand of the family.
* `BlockTables.regProg`, `BlockTables.regIndex`: the register program and the register of a
  quantity.

## Main results

* `Recipe.getD_runRegs_of_pairwise`: a register program over a list sorted by rank, whose
  registers compute their values from earlier ones, holds every value.
* `BlockTables.runRegs_regProg`: the register program reproduces the halo quantities.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace Recipe

/-- **A register program over a sorted list holds every value.** Let `qs` be sorted by `rank`,
let the dependencies of every listed quantity be listed at a smaller rank, and let the register
of every listed quantity compute its value from any registers holding the values of its
dependencies at their first positions. Then the register at the first position of every listed
quantity holds its value. -/
theorem getD_runRegs_of_pairwise {Q : Type*} [BEq Q] [LawfulBEq Q] (input : List Bool)
    (qs : List Q) (reg : Q → Reg) (val rank : Q → ℕ) (deps : Q → List Q)
    (hs : qs.Pairwise fun p q => rank p ≤ rank q)
    (hdeps : ∀ q ∈ qs, ∀ p ∈ deps q, p ∈ qs ∧ rank p < rank q)
    (hreg : ∀ q ∈ qs, ∀ regs : List ℕ,
      (∀ p ∈ deps q, regs.getD (qs.idxOf p) 0 = val p) → (reg q).eval input regs = val q)
    {q : Q} (hq : q ∈ qs) :
    (runRegs input (qs.map reg)).getD (qs.idxOf q) 0 = val q := by
  have key (i : ℕ) : ∀ hi : i < qs.length,
      (runRegs input (qs.map reg)).getD i 0 = val qs[i] := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hl : i < (qs.map reg).length := by simpa using hi
      rw [getD_runRegs input _ hl, List.getElem_map]
      refine hreg _ (List.getElem_mem hi) _ fun p hp => ?_
      obtain ⟨hpq, hlt⟩ := hdeps _ (List.getElem_mem hi) p hp
      have hj : qs.idxOf p < qs.length := List.idxOf_lt_length_of_mem hpq
      have hji : qs.idxOf p < i := by
        by_contra hge
        push Not at hge
        rcases hge.lt_or_eq with hgt | heq
        · have h₁ := List.pairwise_iff_getElem.mp hs i (qs.idxOf p) hi hj hgt
          simp only [List.getElem_idxOf] at h₁
          omega
        · subst heq
          simp only [List.getElem_idxOf] at hlt
          omega
      rw [getD_runRegs_take input _ hji, ih _ hji hj, List.getElem_idxOf hj]
  have hj := List.idxOf_lt_length_of_mem hq
  rw [key _ hj, List.getElem_idxOf hj]

end Recipe

namespace BinaryLane

open NativeOwnerSchedule PlacementTable.NativeBlock

namespace BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D}
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r : ℕ}

namespace VertexIteration

/-- Words have no dependencies. -/
theorem deps_word {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F)
    (q : T.IterationWord r k n) : history.deps v e (.word q) = [] := by
  cases history with
  | nil => rfl
  | cons => rfl

/-- **The halo quantities depend only on the layout bits.** -/
theorem quantities_eq_of_layouts {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F₁ F₂ : Level (T.outputBases k n) T.degree r} (h₁ : VertexIteration T r k L F₁)
    (h₂ : VertexIteration T r k L F₂) (hl : h₁.layouts = h₂.layouts)
    (W : Set (Arc (T.outputBases k n) T.degree r))
    (X : Set (Fin (T.outputBases k n) × BitString r)) :
    h₁.quantities v e W X = h₂.quantities v e W X ∧ h₁.deps v e = h₂.deps v e := by
  obtain ⟨rfl, same⟩ := eq_of_layouts h₁ h₂ hl
  cases eq_of_heq same
  exact ⟨rfl, rfl⟩

end VertexIteration

open VertexIteration

section Layouts

variable {k n : ℕ} (L : Level n T.degree (T.inputLanes r k))

open Classical in
/-- **The halo quantities of some layout bits** at a terminal position: those of the placement
history from `L` with these layout bits, if there is one. -/
noncomputable def layoutQuantities (lam : List (List Bool))
    (x : Fin (T.outputBases k n) × BitString r) : List (T.HaloQuantity r k n) :=
  if hl : ∃ p : (F : Level (T.outputBases k n) T.degree r) × VertexIteration T r k L F,
      p.2.layouts = lam then
    hl.choose.2.quantities v e ∅ {x}
  else []

open Classical in
/-- **The dependencies of some layout bits**: those of the placement history from `L` with these
layout bits, if there is one. -/
noncomputable def layoutDeps (lam : List (List Bool)) (q : T.HaloQuantity r k n) :
    List (T.HaloQuantity r k n) :=
  if hl : ∃ p : (F : Level (T.outputBases k n) T.degree r) × VertexIteration T r k L F,
      p.2.layouts = lam then
    hl.choose.2.deps v e q
  else []

variable {L}

theorem layoutQuantities_layouts {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L F) (x : Fin (T.outputBases k n) × BitString r) :
    layoutQuantities v e L history.layouts x = history.quantities v e ∅ {x} := by
  have hl : ∃ p : (F : Level (T.outputBases k n) T.degree r) × VertexIteration T r k L F,
      p.2.layouts = history.layouts := ⟨⟨F, history⟩, rfl⟩
  rw [layoutQuantities, dite_eq_left hl]
  exact (quantities_eq_of_layouts v e _ history hl.choose_spec ∅ {x}).1

theorem layoutDeps_layouts {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L F) :
    layoutDeps v e L history.layouts = history.deps v e := by
  have hl : ∃ p : (F : Level (T.outputBases k n) T.degree r) × VertexIteration T r k L F,
      p.2.layouts = history.layouts := ⟨⟨F, history⟩, rfl⟩
  funext q
  rw [layoutDeps, dite_eq_left hl]
  exact congrFun (quantities_eq_of_layouts v e _ history hl.choose_spec ∅ ∅).2 q

end Layouts

/-- **A width is determined by its dependencies, across histories.** Two selections of placement
histories from one input network with the same layout bits, both following the fixed grid,
agreeing on the dependencies of a width agree on that width. -/
theorem value_congr_of_layouts {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {N : L.Network K} {F₁ F₂ : Level (T.outputBases k n) T.degree r}
    {h₁ : VertexIteration T r k L F₁} {h₂ : VertexIteration T r k L F₂}
    (hl : h₁.layouts = h₂.layouts) {M₁ : F₁.Network K} {M₂ : F₂.Network K}
    {tape₁ tape₂ : T.IterationTape r k n} (sel₁ : SelectedBlocks v r h₁ N M₁ tape₁)
    (sel₂ : SelectedBlocks v r h₂ N M₂ tape₂) (hg₁ : sel₁.AllFollowGrid)
    (hg₂ : sel₂.AllFollowGrid) (b s a : ℕ)
    (hd : ∀ p ∈ h₁.deps v e (.width b s a), sel₁.value e p = sel₂.value e p) :
    sel₁.value e (.width b s a) = sel₂.value e (.width b s a) := by
  obtain ⟨rfl, same⟩ := eq_of_layouts h₁ h₂ hl
  cases eq_of_heq same
  exact sel₁.value_congr e sel₂ hg₁ hg₂ b s a hd

section Family

variable {k n Wd : ℕ} {L : Level n T.degree (T.inputLanes r k)} {N : L.Network K} {I : Type}
  {F : I → Level (T.outputBases k n) T.degree r} {M : (i : I) → (F i).Network K}
  {paths : (i : I) → VertexIteration T r k L (F i)}
  {dec : SelectionDecoder (T.IterationTape r k n) I}
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
  (bound : ∀ i, TapeFits v e r k n Wd (dec.write i))

/-- **The selection of a summand** of a family with fixed-grid certificates. -/
noncomputable def decodedSelection (i : I) : SelectedBlocks v r (paths i) N (M i) (dec.write i) :=
  (SelectedBlocks.of_gridWords (fixed i)).choose

theorem decodedSelection_allFollowGrid (i : I) : (decodedSelection v fixed i).AllFollowGrid :=
  (SelectedBlocks.of_gridWords (fixed i)).choose_spec

/-- The value of a halo quantity at a guess tape: its value in the selection of the decoded
summand, `0` if the tape decodes to none. -/
noncomputable def tapeValue (t : BitString (guessBitCharge T r k n Wd))
    (q : T.HaloQuantity r k n) : ℕ :=
  ((chargedDecoder v e dec bound).read t).elim 0 fun j => (decodedSelection v fixed j).value e q

theorem tapeValue_of_read {t : BitString (guessBitCharge T r k n Wd)} {j : I}
    (hj : (chargedDecoder v e dec bound).read t = some j) (q : T.HaloQuantity r k n) :
    tapeValue v e fixed bound t q = (decodedSelection v fixed j).value e q := by
  simp [tapeValue, hj]

open Classical in
/-- **The table of a width**: its realized values over the guess tapes of the decoded summands
with layout bits `lam`, keyed by the values of its dependencies. -/
noncomputable def widthTable (lam : List (List Bool)) (q : T.HaloQuantity r k n) :
    List (List ℕ × ℕ) :=
  Recipe.realized
    (fun t : BitString (guessBitCharge T r k n Wd) =>
      ∃ j, (chargedDecoder v e dec bound).read t = some j ∧ (paths j).layouts = lam)
    (fun t => (layoutDeps v e L lam q).map (tapeValue v e fixed bound t))
    (fun t => tapeValue v e fixed bound t q)

open Classical in
/-- **The register of a halo quantity**: a word is read from its positions in the union halo, a
width is looked up in its table, keyed by the registers of its dependencies. -/
noncomputable def quantityReg (lam : List (List Bool))
    (x : Fin (T.outputBases k n) × BitString r) : T.HaloQuantity r k n → Recipe.Reg
  | .word w => .word (wordPos v e L Wd x w)
  | .width b s a =>
    .look ((layoutDeps v e L lam (.width b s a)).map (layoutQuantities v e L lam x).idxOf)
      (widthTable v e fixed bound lam (.width b s a))

/-- **The register program of some layout bits** at a terminal position: one register per halo
quantity, in sorted order. It depends only on the family, the layout bits and the position. -/
noncomputable def regProg (lam : List (List Bool)) (x : Fin (T.outputBases k n) × BitString r) :
    List Recipe.Reg :=
  (layoutQuantities v e L lam x).map (quantityReg v e fixed bound lam x)

open Classical in
/-- **The register of a halo quantity** in the register program: its first position. -/
noncomputable def regIndex (L : Level n T.degree (T.inputLanes r k)) (lam : List (List Bool))
    (x : Fin (T.outputBases k n) × BitString r) (q : T.HaloQuantity r k n) : ℕ :=
  (layoutQuantities v e L lam x).idxOf q

/-- **The register program reproduces the halo quantities.** On the guess tape of a decoded
summand, restricted to the union halo of a terminal position `x`, the register program of the
layout bits of the summand holds, at the register of every halo quantity, its value in the
selection of the summand. -/
theorem runRegs_regProg {t : BitString (guessBitCharge T r k n Wd)} {j : I}
    (hj : (chargedDecoder v e dec bound).read t = some j)
    (x : Fin (T.outputBases k n) × BitString r) {q : T.HaloQuantity r k n}
    (hq : q ∈ (paths j).quantities v e ∅ {x}) :
    (Recipe.runRegs (List.ofFn (t ∘ unionEmbedding v e L Wd x))
        (regProg v e fixed bound (paths j).layouts x)).getD
      (regIndex v e L (paths j).layouts x q) 0 = (decodedSelection v fixed j).value e q := by
  classical
  have hw : dec.write j = ((iterationBits v e r k n Wd).symm t).val := dec.write_read _ _ hj
  unfold regProg regIndex
  rw [layoutQuantities_layouts]
  refine Recipe.getD_runRegs_of_pairwise _ _ _ _ HaloQuantity.rank ((paths j).deps v e)
    ((paths j).pairwise_quantities v e ∅ {x}) (fun q hq p hp => ?_) (fun q hq regs hregs => ?_) hq
  · rcases q with w | ⟨b, s, a⟩
    · simp [deps_word] at hp
    · exact (paths j).deps_mem_quantities v e ∅ {x} hq p hp
  · rcases q with w | ⟨b, s, a⟩
    · have hw' : w ∈ (paths j).haloWords v e ∅ {x} := by
        rcases ((paths j).mem_quantities v e ∅ {x} _).mp hq with h | h
        · obtain ⟨w', hw', he⟩ := List.mem_map.mp h
          cases he
          exact ((paths j).mem_wordList v e ∅ {x} _).mp hw'
        · exact absurd ((paths j).rank_pos_of_mem_widthList h) (lt_irrefl 0)
      change (Recipe.Reg.word (wordPos v e L Wd x w)).eval _ regs = tapeWord v e (dec.write j) w
      rw [(paths j).eval_wordPos_of_mem v e hw' t regs, hw]
    · change (Recipe.Reg.look ((layoutDeps v e L (paths j).layouts (.width b s a)).map
          (layoutQuantities v e L (paths j).layouts x).idxOf)
          (widthTable v e fixed bound (paths j).layouts (.width b s a))).eval _ regs = _
      rw [layoutQuantities_layouts, layoutDeps_layouts]
      refine Recipe.Reg.eval_look_of_lookup ?_
      have hkey : Recipe.keyOfRegs regs
          (((paths j).deps v e (.width b s a)).map ((paths j).quantities v e ∅ {x}).idxOf) =
          (layoutDeps v e L (paths j).layouts (.width b s a)).map
            (tapeValue v e fixed bound t) := by
        rw [layoutDeps_layouts, Recipe.keyOfRegs, List.map_map]
        exact List.map_congr_left fun p hp => (hregs p hp).trans (tapeValue_of_read v e fixed
          bound hj p).symm
      have cong : ∀ t₁ t₂ : BitString (guessBitCharge T r k n Wd),
          (∃ j', (chargedDecoder v e dec bound).read t₁ = some j' ∧
            (paths j').layouts = (paths j).layouts) →
          (∃ j', (chargedDecoder v e dec bound).read t₂ = some j' ∧
            (paths j').layouts = (paths j).layouts) →
          (layoutDeps v e L (paths j).layouts (.width b s a)).map
              (tapeValue v e fixed bound t₁) =
            (layoutDeps v e L (paths j).layouts (.width b s a)).map
              (tapeValue v e fixed bound t₂) →
          tapeValue v e fixed bound t₁ (.width b s a) =
            tapeValue v e fixed bound t₂ (.width b s a) := by
        intro t₁ t₂ ht₁ ht₂ hk
        obtain ⟨j₁, hj₁, hl₁⟩ := ht₁
        obtain ⟨j₂, hj₂, hl₂⟩ := ht₂
        rw [tapeValue_of_read v e fixed bound hj₁, tapeValue_of_read v e fixed bound hj₂]
        rw [← hl₁, layoutDeps_layouts] at hk
        refine value_congr_of_layouts v e (hl₁.trans hl₂.symm) _ _
          (decodedSelection_allFollowGrid v fixed j₁)
          (decodedSelection_allFollowGrid v fixed j₂) b s a fun p hp => ?_
        have := List.map_inj_left.mp hk p hp
        rwa [tapeValue_of_read v e fixed bound hj₁, tapeValue_of_read v e fixed bound hj₂]
          at this
      rw [hkey, ← tapeValue_of_read v e fixed bound hj (.width b s a)]
      exact Recipe.lookup_realized cong ⟨j, hj, rfl⟩

end Family

end BlockTables

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking
