/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation.LayerExpect
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation.State
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Approximation.ShrinkBatch
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified one-layer DNF bounds and `d`-layer inductive error accumulation

This module completes the bottom-up constant-depth `SignedPairDNF` circuit approximation engine
for Rossman's `k`-clique lower bound [Rossman2008] by:

1. Bounding truncation and high-potential node events of `diffExpand`, `approxAndRaw`, and
   `restrictRawSigned` uniformly for both unplanted (`bernProb`) and planted
   (`bernExpect ∘ cUProb`) distributions via a subadditive `EventMeasure` abstraction.
2. Defining the combined unplanted and planted error predicates `BadUnplanted` and `BadPlanted`.
3. Proving the unified one-layer error decomposition (`oneStep_layerErr_le`) and `m`-layer
   inductive error accumulation (`multiStep_unplanted_le`, `multiStep_planted_le`) over
   `layerExpect (stepApproxState prog P)`.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.BadUnplanted`: combined unplanted failure event
  (`allGood = false` or failure of `AllAgree` on `E_X = ∅`).
* `Cslib.Circuits.Boolean.RossmanClique.BadPlanted`: combined planted failure event
  (`allGood = false`, failure of `AllAgree`, or failure of `AllSmall` on `cliqueEdges X`).

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.multiStep_unplanted_le`: accumulates per-layer unplanted
  error `δ_layer / 3` across `m` nested vertex-subsampling layers.
* `Cslib.Circuits.Boolean.RossmanClique.multiStep_planted_le`: accumulates planted-weighted error
  across `m` nested vertex-subsampling layers, tracking both the vertex-weight factor
  `(P.q ^ P.k) ^ m * U.card.choose P.k` and the ambient shrinkage term
  `(P.q ^ P.k) ^ P.d * n.choose P.k`.

## Implementation notes

* `EventMeasure` abstracts the four subadditivity laws shared by the unplanted measure
  `unpMeas` (`bernProb` at `E_X = ∅`) and the planted measure `plMeas` (`bernExpect ∘ cUProb`,
  a private classical-decidability wrapper around `sliceProb` at `E_X = cliqueEdges X`), allowing
  `oneStep_rawDNF_le`, `oneStep_rawBadEval_le`, and `oneStep_restrBad_le` to be proved once and
  specialized cleanly.
* `oneStep_layerErr_le` and `multiStep_layerErr_le` likewise unify the unplanted (`scale = 1`,
  `W _ = 1`) and planted (`scale = P.q ^ P.k`, `W U = U.card.choose P.k`) inductions.
* `RestrGateNodeBounds` (private `Prop`-valued `structure`) and `BranchDNFBounds` (from
  `Approximation.ShrinkBatch`) replace multi-conjunct tuple return types, keeping all proofs
  free of positional projection chains.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset Cslib.Circuits
  Cslib.Circuits.Boolean

variable {n : ℕ}

/-! ### Section 1: Gate-level DNF node and weight bounds -/

section GateDNFBounds

variable {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)

/-- Raw width `rRaw s r` dominates `(s + 1) * r` whenever `1 ≤ s`. -/
private theorem succ_mul_le_rRaw {s r : ℕ} (hs : 1 ≤ s) : (s + 1) * r ≤ rRaw s r := by
  unfold rRaw
  have h1 : (s + 1) * r ≤ s * ((s + 1) * r + r) := by
    calc (s + 1) * r ≤ (s + 1) * r + r := Nat.le_add_right _ _
      _ = 1 * ((s + 1) * r + r) := (one_mul _).symm
      _ ≤ s * ((s + 1) * r + r) := Nat.mul_le_mul_right _ hs
  omega

/-- Shared node-size, support, truncation-inclusion, and weight bounds for `diffExpand` of a gate
at depth `≤ st.level`. -/
private theorem diffGate_bounds {P : ApproxParams} (hP : ParamsStepOK n P)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hgood : st.allGood = true)
    (j : Fin g) (hjd : prog.depthsWith Unbounded.andOrCost j ≤ st.level) :
    BranchDNFBounds (cliqueEdges U) P.p (P.rRawAt st.level)
      (P.γ * ((2 : ℝ) ^ P.rPosAt st.level * P.γ) ^ P.s)
      (P.γ * (1 + (2 : ℝ) ^ P.rPosAt st.level * P.γ) ^ P.s)
      (diffExpand P.s (st.wireApprox (.gate j)).body.dom (st.wireApprox (.gate j)).body ∅).trunc
      (diffExpand P.s (st.wireApprox (.gate j)).body.dom
        (st.wireApprox (.gate j)).body ∅).nodes := by
  set r := widthAt P.s st.level
  set rOut := P.rRawAt st.level
  set F := (st.wireApprox (.gate j)).body
  have hp0 := hP.hp0
  have hγ0 := hP.hγ0
  obtain ⟨hdom_wf, hdom_sp, hneg_wf⟩ := hval.wellFormed hgood (.gate j) hjd
  have hrle1 : (P.s + 1) * r ≤ rOut := succ_mul_le_rRaw hP.hs
  have hdom_card : ∀ A ∈ F.dom, A.card ≤ r := fun A hA => by
    obtain ⟨_, hcard, _⟩ := hdom_wf A hA
    exact hcard
  have hdom_sub : ∀ A ∈ F.dom, A ⊆ cliqueEdges U := fun A hA => by
    obtain ⟨_, _, hsub⟩ := hdom_wf A hA
    exact hsub
  have hF_sp : IsSpread P.p P.γ F.dom ∧ (∀ A ∈ F.dom, A.card ≤ r) ∧
      ∀ A ∈ F.dom, IsSpread P.p P.γ (F.neg A) ∧ ∀ C ∈ F.neg A, C.card ≤ r := by
    refine ⟨hdom_sp, hdom_card, fun A hA => ?_⟩
    obtain ⟨hneg_terms, hneg_sp, _⟩ := hneg_wf A hA
    refine ⟨hneg_sp, fun C hC => ?_⟩
    obtain ⟨_, hcardC, _⟩ := hneg_terms C hC
    exact hcardC
  have hadd : r + P.s * r = (P.s + 1) * r := by ring
  have hdom : weightSum P.p F.dom ≤ P.γ :=
    weightSum_le_of_isSpread (fun A hA => (hdom_wf A hA).1) hdom_sp
  have hnodes : ∀ x ∈ (diffExpand P.s F.dom F ∅).nodes, x.card ≤ rOut ∧ x ⊆ cliqueEdges U := by
    intro x hx
    obtain ⟨_, hcard, hsub⟩ := diffExpand_nodes_props (V := cliqueEdges U) (r₀ := r) (r := r)
      (fun B hB => ⟨hdom_card B hB, hdom_sub B hB⟩)
      ⟨fun A hA => ⟨hdom_card A hA, hdom_sub A hA⟩,
       fun A hA C hC => by
         obtain ⟨hneg_terms, _, _⟩ := hneg_wf A hA
         obtain ⟨_, hcC, hsC⟩ := hneg_terms C hC
         exact ⟨hcC, hsC⟩⟩ x hx
    exact ⟨by omega, hsub⟩
  refine
    { card_le := fun x hx => (hnodes x hx).1
      subset := fun x hx => (hnodes x hx).2
      trunc_subset_nodes := fun x hx => diffExpand_trunc_subset_nodes P.s _ _ ∅ hx
      trunc_weight_le := (hadd ▸ diffExpand_trunc_weight_le (s := P.s) (r₀ := r) (r := r) hp0 hγ0
        hdom_card hF_sp).trans (mul_le_mul_of_nonneg_right hdom (by positivity))
      nodes_weight_le := (hadd ▸ diffExpand_nodes_weight_le (s := P.s) (r₀ := r) (r := r) hp0 hγ0
        hdom_card hF_sp).trans (mul_le_mul_of_nonneg_right hdom (by positivity)) }

/-- Width and support bounds for the three restriction DNFs of a non-`.not` gate. -/
private structure RestrGateNodeBounds (U' : Finset (Fin n)) (G_step : Finset (Edge n))
    (s rNext : ℕ) (F : PairDNF n) : Prop where
  fiber_card_le : ∀ y ∈ restrictFiberNodes U' G_step s F, y.card ≤ rNext
  fiber_subset : ∀ y ∈ restrictFiberNodes U' G_step s F, y ⊆ cliqueEdges U'
  zero_card_le : ∀ y ∈ (posBranch s (restrictZeroList U' G_step F)).nodes, y.card ≤ rNext
  zero_subset : ∀ y ∈ (posBranch s (restrictZeroList U' G_step F)).nodes, y ⊆ cliqueEdges U'
  diff_card_le : ∀ y ∈ (diffExpand s (restrictDZero U' G_step s F)
    (restrictPosPair U' G_step s F) ∅).nodes, y.card ≤ rNext
  diff_subset : ∀ y ∈ (diffExpand s (restrictDZero U' G_step s F)
    (restrictPosPair U' G_step s F) ∅).nodes, y ⊆ cliqueEdges U'

/-- Shared node-size and support bounds for the three restriction DNFs of a non-`.not` gate. -/
private theorem restrGate_nodes_bounds {P : ApproxParams} (hP : ParamsStepOK n P)
    {U U' : Finset (Fin n)} {G_ext G_step : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (k : Fin g) (hkd : prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1)
    (hne : (prog.lines k).op ≠ .not) :
    RestrGateNodeBounds U' G_step P.s (widthAt P.s (st.level + 1))
      (rawGateAt prog P U st k).body := by
  set rOut := P.rRawAt st.level
  set rNext := widthAt P.s (st.level + 1)
  set F := (rawGateAt prog P U st k).body
  obtain ⟨hdom_raw, _, hneg_raw⟩ := rawGateAt_wellFormed prog hP hval hlt hgood k hkd hne
  have h1r : (P.s + 1) * rOut ≤ rNext :=
    Nat.mul_le_mul_left (P.s + 1) (Nat.le_mul_of_pos_left rOut hP.hs)
  have h2r : P.s * rOut ≤ rNext :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos P.s)
  have h3r : P.s * rOut + P.s * (P.s * rOut) = rNext := by
    change P.s * rOut + P.s * (P.s * rOut) = (P.s + 1) * (P.s * rOut)
    ring
  -- Common width/support bound for any list of restricted negative clause families.
  have hlist_props : ∀ {S : Finset (Finset (Edge n))},
      (∀ A₀ ∈ S, A₀ ∈ F.dom) →
      ∀ D ∈ S.toList.map (fun A₀ => restrictPosDNF U' G_step (F.neg A₀)),
        ∀ C ∈ D, C.card ≤ rOut ∧ C ⊆ cliqueEdges U' := by
    intro S hS D hD C hC
    obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hD
    obtain ⟨B₀, hB₀, rfl⟩ := mem_image.mp hC
    obtain ⟨hneg_terms, _, _⟩ := hneg_raw A₀ (hS A₀ (mem_toList.mp hA₀))
    obtain ⟨_, hcardB, _⟩ := hneg_terms B₀ (mem_filter.mp hB₀).1
    exact ⟨(card_le_card inter_subset_left).trans hcardB, inter_subset_right⟩
  have hfib_props : ∀ A', ∀ D ∈ restrictFiber U' G_step F A',
      ∀ C ∈ D, C.card ≤ rOut ∧ C ⊆ cliqueEdges U' := fun A' =>
    hlist_props fun _ hA => (mem_filter.mp (mem_filter.mp hA).1).1
  have hzero_props : ∀ D ∈ restrictZeroList U' G_step F,
      ∀ C ∈ D, C.card ≤ rOut ∧ C ⊆ cliqueEdges U' :=
    hlist_props fun _ hA => (mem_filter.mp (mem_filter.mp hA).1).1
  have hdom_card : ∀ A' ∈ restrictPosDom U' G_step F, A'.card ≤ rOut ∧ A' ⊆ cliqueEdges U' := by
    intro A' hA'
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
    exact ⟨(card_le_card inter_subset_left).trans
      (hdom_raw A (mem_filter.mp (mem_filter.mp hA).1).1).1, inter_subset_right⟩
  -- Deduce width and support bounds for the fiber, zero-list, and diffExpand restriction DNFs.
  have hfib : ∀ y ∈ restrictFiberNodes U' G_step P.s F, y.card ≤ rNext ∧ y ⊆ cliqueEdges U' := by
    intro y hy
    obtain ⟨A', hA', hyA⟩ := mem_biUnion.mp hy
    obtain ⟨B, hB0, rfl⟩ := mem_image.mp hyA
    have hA'p := hdom_card A' hA'
    have hp := posBranch_nodes_props (V := cliqueEdges U') (r := rOut) (hfib_props A') B hB0
    have hcu := card_union_le A' B
    have hsum : (P.s + 1) * rOut = rOut + P.s * rOut := by ring
    exact ⟨by omega, union_subset hA'p.2 hp.2⟩
  have hzero : ∀ y ∈ (posBranch P.s (restrictZeroList U' G_step F)).nodes,
      y.card ≤ rNext ∧ y ⊆ cliqueEdges U' := fun y hy =>
    let hp := posBranch_nodes_props (V := cliqueEdges U') (r := rOut) hzero_props y hy
    ⟨hp.1.trans h2r, hp.2⟩
  have hdiff : ∀ y ∈ (diffExpand P.s (restrictDZero U' G_step P.s F)
      (restrictPosPair U' G_step P.s F) ∅).nodes, y.card ≤ rNext ∧ y ⊆ cliqueEdges U' := by
    intro y hy
    obtain ⟨_, hcard, hsub⟩ := diffExpand_nodes_props (V := cliqueEdges U')
      (r₀ := P.s * rOut) (r := P.s * rOut)
      (D₀ := restrictDZero U' G_step P.s F) (F := restrictPosPair U' G_step P.s F)
      (fun B hB0 => posBranch_nodes_props (V := cliqueEdges U') (r := rOut) hzero_props B
        (posBranch_accept_subset_nodes P.s _ hB0))
      ⟨fun A' hA' => ⟨(hdom_card A' hA').1.trans (Nat.le_mul_of_pos_left rOut hP.hs),
          (hdom_card A' hA').2⟩,
       fun A' _ C hC => posBranch_nodes_props (V := cliqueEdges U') (r := rOut) (hfib_props A') C
          (posBranch_accept_subset_nodes P.s _ hC)⟩ y hy
    exact ⟨by omega, hsub⟩
  exact
    { fiber_card_le := fun y hy => (hfib y hy).1
      fiber_subset := fun y hy => (hfib y hy).2
      zero_card_le := fun y hy => (hzero y hy).1
      zero_subset := fun y hy => (hzero y hy).2
      diff_card_le := fun y hy => (hdiff y hy).1
      diff_subset := fun y hy => (hdiff y hy).2 }

end GateDNFBounds

/-! ### Section 2: Subadditive `EventMeasure` and unified one-layer DNF bounds -/

section EventMeasures

/-- Subadditive measure on graph/clique events `(G, E_X) ↦ Prop` unifying unplanted (`bernProb`)
and planted (`bernExpect ∘ cUProb`) one-layer error bounds. -/
private structure EventMeasure (n : ℕ) where
  eval : (Finset (Edge n) → Finset (Edge n) → Prop) → ℝ
  mono : ∀ {P Q}, (∀ G E_X, P G E_X → Q G E_X) → eval P ≤ eval Q
  or_le : ∀ P Q, eval (fun G E_X => P G E_X ∨ Q G E_X) ≤ eval P + eval Q
  exists_le : ∀ {ι : Type} (I : Finset ι) (P : ι → Finset (Edge n) → Finset (Edge n) → Prop),
    eval (fun G E_X => ∃ i ∈ I, P i G E_X) ≤ ∑ i ∈ I, eval (P i)
  eq_zero : ∀ {P}, (∀ G E_X, ¬P G E_X) → eval P = 0

private theorem EventMeasure.or3_le (μ : EventMeasure n)
    (P Q R : Finset (Edge n) → Finset (Edge n) → Prop) :
    μ.eval (fun G E_X => P G E_X ∨ Q G E_X ∨ R G E_X) ≤ μ.eval P + μ.eval Q + μ.eval R := by
  have h1 := μ.or_le P (fun G E_X => Q G E_X ∨ R G E_X)
  have h2 := μ.or_le Q R
  linarith

private theorem EventMeasure.or_guard_left_le (μ : EventMeasure n) (c : Prop)
    (P Q : Finset (Edge n) → Finset (Edge n) → Prop) :
    μ.eval (fun G E_X => (c ∧ P G E_X) ∨ Q G E_X) ≤ μ.eval P + μ.eval Q :=
  (μ.mono fun _ _ h => h.imp And.right id).trans (μ.or_le P Q)

private theorem EventMeasure.or3_guard_mid_le (μ : EventMeasure n) (c : Prop)
    (P Q R : Finset (Edge n) → Finset (Edge n) → Prop) :
    μ.eval (fun G E_X => P G E_X ∨ (c ∧ Q G E_X) ∨ R G E_X) ≤ μ.eval P + μ.eval Q + μ.eval R :=
  (μ.mono fun _ _ h => h.imp id (fun h' => h'.imp And.right id)).trans (μ.or3_le P Q R)

private theorem EventMeasure.exists_andOr_guarded_le {g : ℕ}
    (prog : Program Unbounded.signature (edgeCount n) g) (μ : EventMeasure n)
    {c : Fin g → Prop} {Q : Fin g → Finset (Edge n) → Finset (Edge n) → Prop}
    {B : ℝ} (hB0 : 0 ≤ B) (hbound : ∀ k, c k → (prog.lines k).op ≠ .not → μ.eval (Q k) ≤ B) :
    μ.eval (fun G E_X => ∃ k : Fin g, c k ∧ (prog.lines k).op ≠ .not ∧ Q k G E_X) ≤
      (prog.cost Unbounded.andOrCost : ℝ) * B := by
  classical
  let I : Finset (Fin g) := univ.filter fun k => (prog.lines k).op ≠ .not
  have hcard : I.card = prog.cost Unbounded.andOrCost :=
    (Unbounded.cost_andOrCost_eq_card prog).symm
  have h1 : μ.eval (fun G E_X => ∃ k : Fin g, c k ∧ (prog.lines k).op ≠ .not ∧ Q k G E_X) ≤
      μ.eval (fun G E_X => ∃ k ∈ I, c k ∧ Q k G E_X) :=
    μ.mono fun _ _ ⟨k, hc, hne, hq⟩ => ⟨k, mem_filter.mpr ⟨mem_univ k, hne⟩, hc, hq⟩
  refine h1.trans ((μ.exists_le I _).trans ?_)
  calc ∑ k ∈ I, μ.eval (fun G E_X => c k ∧ Q k G E_X)
      ≤ ∑ _k ∈ I, B := by
        refine sum_le_sum fun k hk => ?_
        by_cases hc : c k
        · exact (μ.mono fun _ _ h => h.2).trans (hbound k hc (mem_filter.mp hk).2)
        · rw [μ.eq_zero fun _ _ h => hc h.1]
          exact hB0
    _ = (prog.cost Unbounded.andOrCost : ℝ) * B := by rw [sum_const, nsmul_eq_mul, hcard]

private noncomputable def unpMeas (U : Finset (Fin n)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    EventMeasure n where
  eval Q := bernProb (cliqueEdges U) p (fun G => Q G ∅)
  mono h := bernProb_mono hp0 hp1 fun G _ hG => h G ∅ hG
  or_le P Q := bernProb_or_le (cliqueEdges U) hp0 hp1 (fun G => P G ∅) (fun G => Q G ∅)
  exists_le I Q := bernProb_exists_le I (cliqueEdges U) hp0 hp1 (fun i G => Q i G ∅)
  eq_zero h := by
    unfold bernProb
    rw [bernExpect_congr (g := fun _ => 0) fun G _ => by simp [h G ∅], bernExpect_const]

/-- Classical-decidability wrapper around `sliceProb` avoiding `DecidablePred` diamond overhead. -/
private noncomputable def cUProb (U : Finset (Fin n)) (k : ℕ) (P : Finset (Fin n) → Prop) : ℝ :=
  @sliceProb (Fin n) U k P (fun X => Classical.propDecidable (P X))

private theorem cUProb_eq_sliceProb (U : Finset (Fin n)) (k : ℕ)
    (P : Finset (Fin n) → Prop) [DecidablePred P] :
    cUProb U k P = sliceProb U k P := by
  unfold cUProb sliceProb
  congr 3
  ext X
  simp only [mem_filter]

open scoped Classical in
private theorem cUProb_mul_choose_eq (U : Finset (Fin n)) (k : ℕ) (P : Finset (Fin n) → Prop) :
    (U.card.choose k : ℝ) * cUProb U k P =
      ∑ X ∈ U.powersetCard k, if P X then (1 : ℝ) else 0 := by
  by_cases hch : U.card.choose k = 0
  · have hemp : U.powersetCard k = ∅ := by
      rw [← card_eq_zero, card_powersetCard]
      exact hch
    simp [hch, hemp]
  · have hpos : (U.card.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hch
    rw [cUProb_eq_sliceProb, sliceProb, mul_div_cancel₀ _ hpos, card_filter, Nat.cast_sum]
    exact sum_congr rfl fun _ _ => by split_ifs <;> simp

open scoped Classical in
private noncomputable def plMeas (U : Finset (Fin n)) (k : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : EventMeasure n where
  eval Q := bernExpect (cliqueEdges U) p (fun G => cUProb U k (fun X => Q G (cliqueEdges X)))
  mono h := bernExpect_le_bernExpect hp0 hp1 fun G _ => by
    rw [cUProb_eq_sliceProb, cUProb_eq_sliceProb]
    exact sliceProb_mono U k fun X _ hX => h G _ hX
  or_le P Q := by
    rw [← bernExpect_add]
    refine bernExpect_le_bernExpect hp0 hp1 fun G _ => ?_
    rw [cUProb_eq_sliceProb, cUProb_eq_sliceProb, cUProb_eq_sliceProb]
    exact sliceProb_or_le U k _ _
  exists_le I Q := by
    rw [← bernExpect_sum]
    refine bernExpect_le_bernExpect hp0 hp1 fun G _ => ?_
    rw [cUProb_eq_sliceProb, sum_congr rfl fun i _ => cUProb_eq_sliceProb U k _]
    exact sliceProb_exists_le I U k _
  eq_zero h := by
    rw [bernExpect_congr (g := fun _ => 0) fun G _ => by
      rw [cUProb_eq_sliceProb, sliceProb, filter_eq_empty_iff.mpr fun X _ => h G _, card_empty,
        Nat.cast_zero, zero_div], bernExpect_const]

private def dnfEvalEv (D : PosDNF n) (G E_X : Finset (Edge n)) : Prop :=
  D.eval (G ∪ E_X)

private def dnfHighPotEv (k : ℕ) (D : PosDNF n) (G E_X : Finset (Edge n)) : Prop :=
  ∃ y ∈ D, y ⊆ G ∪ E_X ∧ ((k : ℝ) + 1) / 4 ≤ potential k (y ∩ E_X)

/-- Helper: `1 ≤ 2 ^ R * (2 * k) ^ k * n ^ (β * k)` for `n ≥ 1` and `β ≥ 0`. -/
private theorem one_le_plantFactor {n k R : ℕ} {β : ℝ} (hn : 1 ≤ n) (hβ : 0 ≤ β) :
    (1 : ℝ) ≤ (2 : ℝ) ^ R * (2 * (k : ℝ)) ^ k * (n : ℝ) ^ (β * (k : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ R := one_le_pow₀ (by norm_num)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using h1
  have h2 : (1 : ℝ) ≤ (2 * (k : ℝ)) ^ k :=
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * k))
  have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (β * (k : ℝ)) := Real.one_le_rpow hn1 (by positivity)
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3

open scoped Classical in
private theorem unpMeas_eval_le {P : ApproxParams} (hP : ParamsStepOK n P)
    {U : Finset (Fin n)} (R : ℕ) {D : PosDNF n}
    (hsub : ∀ F ∈ D, F ⊆ cliqueEdges U) :
    (unpMeas U hP.hp0 hP.hp1).eval (dnfEvalEv D) ≤
      ((2 : ℝ) ^ R * (2 * (P.k : ℝ)) ^ P.k *
        (n : ℝ) ^ (((P.d + 1 : ℕ) : ℝ) * P.βStep * (P.k : ℝ))) * weightSum P.p D := by
  dsimp only [unpMeas, dnfEvalEv]
  have h1 : bernProb (cliqueEdges U) P.p (fun G => D.eval (G ∪ ∅)) ≤ weightSum P.p D := by
    simpa only [union_empty] using bernProb_posDNF_eval_le hP.hp0 hP.hp1 hsub
  have hpf := one_le_plantFactor (n := n) (k := P.k) (R := R)
    (β := ((P.d + 1 : ℕ) : ℝ) * P.βStep) hP.one_le_n
    (mul_nonneg (Nat.cast_nonneg _) hP.hβ0)
  exact h1.trans (le_mul_of_one_le_left (sum_nonneg fun _ _ => pow_nonneg hP.hp0 _) hpf)

private theorem plMeas_dnf_le {g : ℕ} {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n g P δ_layer) {U : Finset (Fin n)} {ℓ R : ℕ}
    (hℓ : ℓ ≤ P.d) (hkU : P.k ≤ U.card) (hsz : sizeThresh n P.βStep ℓ ≤ (U.card : ℝ))
    (useHP : Bool) {D : PosDNF n}
    (hcard : ∀ F ∈ D, F.card ≤ R) (hsub : ∀ F ∈ D, F ⊆ cliqueEdges U) :
    (plMeas U P.k hB.hp0 hB.hp1).eval (cond useHP (dnfHighPotEv P.k D) (dnfEvalEv D)) ≤
      ((2 : ℝ) ^ R * (2 * (P.k : ℝ)) ^ P.k *
        (n : ℝ) ^ (cond useHP (((P.d + 1 : ℕ) : ℝ) * P.βStep * (P.k : ℝ) - ((P.k : ℝ) + 1) / 4)
          (((P.d + 1 : ℕ) : ℝ) * P.βStep * (P.k : ℝ)))) * weightSum P.p D := by
  have hn1 := hB.one_le_n
  have hk2 := hB.two_le_k
  have hβ0 : 0 ≤ ((P.d + 1 : ℕ) : ℝ) * P.βStep := mul_nonneg (Nat.cast_nonneg _) hB.hβ0
  have hU_ge := (half_rpow_le_sizeThresh hn1 hB.hβ0 hℓ hB.hsize_beta).trans hsz
  have hD : ∀ F ∈ D, F.card ≤ R ∧ F ⊆ cliqueEdges U := fun F hF => ⟨hcard F hF, hsub F hF⟩
  cases useHP <;> dsimp only [plMeas, cond, dnfEvalEv, dnfHighPotEv] <;>
    rw [bernExpect_congr fun G _ => cUProb_eq_sliceProb _ _ _, hB.hp_eq]
  · exact bernExpect_plant_posDNF_eval_le hn1 hk2 hβ0 hkU hU_ge hD
  · exact bernExpect_plant_highPotential_le hn1 hk2 hβ0 hkU hU_ge hD

end EventMeasures

section OneStepBounds

variable {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)

/-- Unified one-layer DNF bound for `RawBadEval` (`useNodes = false`) and `RawBadSmall`
(`useNodes = true`) under any subadditive event measure `μ` with linear weight factor `C`. -/
private theorem oneStep_rawDNF_le {P : ApproxParams} (hP : ParamsStepOK n P)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hgood : st.allGood = true)
    (μ : EventMeasure n) (ev : PosDNF n → Finset (Edge n) → Finset (Edge n) → Prop)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ {D : PosDNF n},
      (∀ F ∈ D, F.card ≤ P.rRawAt st.level) → (∀ F ∈ D, F ⊆ cliqueEdges U) →
      μ.eval (ev D) ≤ C * weightSum P.p D)
    (useNodes : Bool) :
    μ.eval (fun G E_X =>
      (∃ j : Fin g, prog.depthsWith Unbounded.andOrCost j ≤ st.level ∧
        (prog.lines j).op ≠ .not ∧
        (st.wireApprox (.gate j)).body.hasNeg = true ∧
        ev (cond useNodes
          (diffExpand P.s (st.wireApprox (.gate j)).body.dom
            (st.wireApprox (.gate j)).body ∅).nodes
          (diffExpand P.s (st.wireApprox (.gate j)).body.dom
            (st.wireApprox (.gate j)).body ∅).trunc) G E_X) ∨
      (∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k = st.level + 1 ∧
        (prog.lines k).op ≠ .not ∧
        ((andRawPosList (gateChildren prog st.wireApprox k) ≠ [] ∧
          ev (cond useNodes
            (posBranch P.s (andRawPosList (gateChildren prog st.wireApprox k))).nodes
            (posBranch P.s (andRawPosList (gateChildren prog st.wireApprox k))).trunc) G E_X) ∨
        ev (cond useNodes
          (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
            (gateChildren prog st.wireApprox k)).nodes
          (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
            (gateChildren prog st.wireApprox k)).trunc) G E_X))) ≤
      (prog.cost Unbounded.andOrCost : ℝ) *
        (C * cond useNodes (P.rawNodesWeight st.level) (P.rawTruncWeight st.level)) := by
  set r := widthAt P.s st.level
  set rPos := P.rPosAt st.level
  set M := P.cleanBound st.level
  set D0W := P.d0Weight st.level
  set W := P.cleanStepWeight st.level
  have hp0 := hP.hp0
  have hγ0 := hP.hγ0
  have hτ0 := hP.hτ0
  have hrle2 : P.s * r ≤ P.rRawAt st.level := Nat.le_add_right _ _
  have hM0 : 0 ≤ M := cleanSpreadBound_nonneg rPos (by linarith [P.thresh_nonneg hP.hL1 0])
  have hdiffW0 : 0 ≤ C * cond useNodes (P.γ * (1 + (2 : ℝ) ^ rPos * P.γ) ^ P.s)
      (P.γ * ((2 : ℝ) ^ rPos * P.γ) ^ P.s) := by
    cases useNodes <;> exact mul_nonneg hC0 (by dsimp only [cond]; positivity)
  have hgateW0 : 0 ≤ C * cond useNodes
      ((1 + (2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s + D0W * ((1 + M) * (1 + W) ^ P.s))
      (((2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s + D0W * W ^ P.s) := by
    cases useNodes <;> dsimp only [cond, D0W, W] <;> positivity
  -- Part A: `diffExpand` terms for previously approximated non-`.not` gates at depth `≤ st.level`.
  have hA : μ.eval (fun G E_X => ∃ j : Fin g, prog.depthsWith Unbounded.andOrCost j ≤ st.level ∧
      (prog.lines j).op ≠ .not ∧
      (st.wireApprox (.gate j)).body.hasNeg = true ∧
      ev (cond useNodes
        (diffExpand P.s (st.wireApprox (.gate j)).body.dom (st.wireApprox (.gate j)).body ∅).nodes
        (diffExpand P.s (st.wireApprox (.gate j)).body.dom
          (st.wireApprox (.gate j)).body ∅).trunc) G E_X) ≤
      (prog.cost Unbounded.andOrCost : ℝ) * (C * cond useNodes
        (P.γ * (1 + (2 : ℝ) ^ rPos * P.γ) ^ P.s)
        (P.γ * ((2 : ℝ) ^ rPos * P.γ) ^ P.s)) := by
    refine μ.exists_andOr_guarded_le prog hdiffW0 fun j hjd _ => ?_
    refine (μ.mono fun _ _ h => h.2).trans ?_
    have hd := diffGate_bounds prog hP hval hgood j hjd
    cases useNodes
    · exact (hC (fun x hx => hd.card_le x (hd.trunc_subset_nodes x hx))
        (fun x hx => hd.subset x (hd.trunc_subset_nodes x hx))).trans
        (mul_le_mul_of_nonneg_left hd.trunc_weight_le hC0)
    · exact (hC hd.card_le hd.subset).trans (mul_le_mul_of_nonneg_left hd.nodes_weight_le hC0)
  -- Part B: `posBranch` and `approxAndRawOut` terms for gates `k` at depth `st.level + 1`.
  have hB : μ.eval (fun G E_X => ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k = st.level + 1 ∧
      (prog.lines k).op ≠ .not ∧
      ((andRawPosList (gateChildren prog st.wireApprox k) ≠ [] ∧
        ev (cond useNodes (posBranch P.s (andRawPosList (gateChildren prog st.wireApprox k))).nodes
          (posBranch P.s (andRawPosList (gateChildren prog st.wireApprox k))).trunc) G E_X) ∨
      ev (cond useNodes
        (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh
          (gateChildren prog st.wireApprox k)).nodes
        (approxAndRawOut (cliqueEdges U) P.p P.τ P.s r P.thresh
          (gateChildren prog st.wireApprox k)).trunc) G E_X)) ≤
      (prog.cost Unbounded.andOrCost : ℝ) * (C * cond useNodes
        ((1 + (2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s + D0W * ((1 + M) * (1 + W) ^ P.s))
        (((2 : ℝ) ^ (P.s * r) * P.γ) ^ P.s + D0W * W ^ P.s)) := by
    refine μ.exists_andOr_guarded_le prog hgateW0 fun k hke hne => ?_
    set ch := gateChildren prog st.wireApprox k
    have hch_wf := gateChildren_wellFormed prog hval hgood hke hne
    have hpb := posBranch_andRawPosList_bounds hp0 hγ0 hch_wf
    have hcd := approxAndRawOut_bounds hP hch_wf
    refine (μ.or_guard_left_le (andRawPosList ch ≠ []) _ _).trans ?_
    cases useNodes
    · have h1 := (hC (fun F hF => (hpb.card_le F (hpb.trunc_subset_nodes F hF)).trans hrle2)
        (fun F hF => hpb.subset F (hpb.trunc_subset_nodes F hF))).trans
        (mul_le_mul_of_nonneg_left hpb.trunc_weight_le hC0)
      have h2 := (hC (fun x hx => hcd.card_le x (hcd.trunc_subset_nodes x hx))
        (fun x hx => hcd.subset x (hcd.trunc_subset_nodes x hx))).trans
        (mul_le_mul_of_nonneg_left hcd.trunc_weight_le hC0)
      dsimp only [cond] at *
      linarith
    · have h1 := (hC (fun F hF => (hpb.card_le F hF).trans hrle2) hpb.subset).trans
        (mul_le_mul_of_nonneg_left hpb.nodes_weight_le hC0)
      have h2 := (hC hcd.card_le hcd.subset).trans
        (mul_le_mul_of_nonneg_left hcd.nodes_weight_le hC0)
      dsimp only [cond] at *
      linarith
  refine (μ.or_le _ _).trans ((add_le_add hA hB).trans_eq ?_)
  cases useNodes <;> dsimp only [ApproxParams.rawNodesWeight, ApproxParams.rawTruncWeight, cond,
    r, rPos, M, D0W, W] <;> ring

/-- Unified one-layer bound for `RawBadEval` combining `oneStep_rawDNF_le` with a per-gate batch
failure bound under any subadditive event measure `μ`. -/
private theorem oneStep_rawBadEval_le {P : ApproxParams} (hP : ParamsStepOK n P)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hgood : st.allGood = true)
    (μ : EventMeasure n) {C B_batch : ℝ} (hC0 : 0 ≤ C) (hB0 : 0 ≤ B_batch)
    (hC : ∀ {D : PosDNF n},
      (∀ F ∈ D, F.card ≤ P.rRawAt st.level) → (∀ F ∈ D, F ⊆ cliqueEdges U) →
      μ.eval (dnfEvalEv D) ≤ C * weightSum P.p D)
    (hbatch : ∀ k : Fin g, prog.depthsWith Unbounded.andOrCost k = st.level + 1 →
      (prog.lines k).op ≠ .not →
      μ.eval (fun G E_X =>
        ∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
          (gateChildren prog st.wireApprox k)).nodes,
          ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ (P.rPosAt st.level) P.thresh
            (andRawItems P.s (gateChildren prog st.wireApprox k)) x).batches,
            ¬b.GoodOn G E_X) ≤ B_batch) :
    μ.eval (RawBadEval prog P U st) ≤
      (prog.cost Unbounded.andOrCost : ℝ) * (C * P.rawTruncWeight st.level) +
        (prog.cost Unbounded.andOrCost : ℝ) * B_batch := by
  let DNFPart : Finset (Edge n) → Finset (Edge n) → Prop := fun G E_X =>
    (∃ j : Fin g, prog.depthsWith Unbounded.andOrCost j ≤ st.level ∧
      (prog.lines j).op ≠ .not ∧
      (st.wireApprox (.gate j)).body.hasNeg = true ∧
      dnfEvalEv (diffExpand P.s (st.wireApprox (.gate j)).body.dom
        (st.wireApprox (.gate j)).body ∅).trunc G E_X) ∨
    (∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k = st.level + 1 ∧ (prog.lines k).op ≠ .not ∧
      ((andRawPosList (gateChildren prog st.wireApprox k) ≠ [] ∧
          dnfEvalEv (posBranch P.s (andRawPosList (gateChildren prog st.wireApprox k))).trunc
            G E_X) ∨
        dnfEvalEv (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
          (gateChildren prog st.wireApprox k)).trunc G E_X))
  let BatPart : Finset (Edge n) → Finset (Edge n) → Prop := fun G E_X =>
    ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k = st.level + 1 ∧ (prog.lines k).op ≠ .not ∧
      ∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
          (gateChildren prog st.wireApprox k)).nodes,
        ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ (P.rPosAt st.level) P.thresh
            (andRawItems P.s (gateChildren prog st.wireApprox k)) x).batches,
          ¬b.GoodOn G E_X
  have hsplit : μ.eval (RawBadEval prog P U st) ≤ μ.eval DNFPart + μ.eval BatPart :=
    (μ.mono (Q := fun G E_X => DNFPart G E_X ∨ BatPart G E_X) fun _ _ h => by
      rcases h with h1 | ⟨k, hke, hne, h2 | h3 | h4⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨k, hke, hne, Or.inl h2⟩)
      · exact Or.inl (Or.inr ⟨k, hke, hne, Or.inr h3⟩)
      · exact Or.inr ⟨k, hke, hne, h4⟩).trans (μ.or_le DNFPart BatPart)
  have hdnf : μ.eval DNFPart ≤
      (prog.cost Unbounded.andOrCost : ℝ) * (C * P.rawTruncWeight st.level) :=
    oneStep_rawDNF_le prog hP hval hgood μ dnfEvalEv hC0 hC false
  have hbat : μ.eval BatPart ≤ (prog.cost Unbounded.andOrCost : ℝ) * B_batch :=
    μ.exists_andOr_guarded_le prog hB0 hbatch
  exact hsplit.trans (add_le_add hdnf hbat)

/-- Unified one-layer bound for `RestrBadEval` (`useNodes = false`) and `RestrBadSmall`
(`useNodes = true`) under any subadditive event measure `μ` with linear weight factor `C`. -/
private theorem oneStep_restrBad_le {P : ApproxParams} (hP : ParamsStepOK n P)
    {U U' : Finset (Fin n)} {G_ext G_step : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (hstep : StepGood prog P U U' G_step st)
    (μ : EventMeasure n) (ev : PosDNF n → Finset (Edge n) → Finset (Edge n) → Prop)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ {D : PosDNF n},
      (∀ F ∈ D, F.card ≤ widthAt P.s (st.level + 1)) → (∀ F ∈ D, F ⊆ cliqueEdges U') →
      μ.eval (ev D) ≤ C * weightSum P.p D)
    (useNodes : Bool) :
    μ.eval (fun G_in E_X => ∃ k : Fin g,
      prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧ (prog.lines k).op ≠ .not ∧
      (ev (cond useNodes (restrictFiberNodes U' G_step P.s (rawGateAt prog P U st k).body)
          (restrictFiberTrunc U' G_step P.s (rawGateAt prog P U st k).body)) G_in E_X ∨
        (restrictZeroA U' G_step (rawGateAt prog P U st k).body ≠ ∅ ∧
          ev (cond useNodes
            (posBranch P.s (restrictZeroList U' G_step (rawGateAt prog P U st k).body)).nodes
            (posBranch P.s (restrictZeroList U' G_step (rawGateAt prog P U st k).body)).trunc)
            G_in E_X) ∨
        (restrictZeroA U' G_step (rawGateAt prog P U st k).body ≠ ∅ ∧
          ev (cond useNodes
            (diffExpand P.s (restrictDZero U' G_step P.s (rawGateAt prog P U st k).body)
              (restrictPosPair U' G_step P.s (rawGateAt prog P U st k).body) ∅).nodes
            (diffExpand P.s (restrictDZero U' G_step P.s (rawGateAt prog P U st k).body)
              (restrictPosPair U' G_step P.s (rawGateAt prog P U st k).body) ∅).trunc)
            G_in E_X))) ≤
      (prog.cost Unbounded.andOrCost : ℝ) * (C * cond useNodes
        (P.restrNodesWeight st.level) (P.restrTruncWeight st.level)) := by
  set rOut := P.rRawAt st.level
  set rNext := widthAt P.s (st.level + 1)
  set γ₁ := P.shrunkStepSpread st.level
  have hp0 := hP.hp0
  have hγsh0 := hP.hγsh0
  have hW0 : 0 ≤ C * cond useNodes (P.restrNodesWeight st.level) (P.restrTruncWeight st.level) := by
    cases useNodes <;> dsimp only [ApproxParams.restrNodesWeight, ApproxParams.restrTruncWeight,
      cond] <;> positivity
  refine μ.exists_andOr_guarded_le prog hW0 fun k hkd hne => ?_
  set F := (rawGateAt prog P U st k).body
  have hraw := rawGateAt_wellFormed prog hP hval hlt hgood k hkd hne
  obtain ⟨⟨hfib_t, hfib_n, hzero_t, hzero_n⟩, hdiff_w⟩ := restrictRawPairDNF_weights_le hp0 hγsh0.le
    hP.hs (hP.hγ_sh_sm st.level hlt) hraw (hstep.shrinkGood k hkd hne)
  have hgp := restrGate_nodes_bounds (U' := U') (G_step := G_step) prog hP hval hlt hgood k hkd hne
  refine (μ.or3_guard_mid_le (restrictZeroA U' G_step F ≠ ∅) _ _ _).trans ?_
  -- Guarded third branch (`diffExpand` on `restrictDZero`) vanishes when `restrictZeroA = ∅`.
  have h3_le : μ.eval (fun G_in E_X => restrictZeroA U' G_step F ≠ ∅ ∧
      ev (cond useNodes
        (diffExpand P.s (restrictDZero U' G_step P.s F) (restrictPosPair U' G_step P.s F) ∅).nodes
        (diffExpand P.s (restrictDZero U' G_step P.s F)
          (restrictPosPair U' G_step P.s F) ∅).trunc) G_in E_X) ≤
      C * cond useNodes (γ₁ * (1 + (2 : ℝ) ^ rNext * γ₁) ^ P.s)
        (γ₁ * ((2 : ℝ) ^ rNext * γ₁) ^ P.s) := by
    by_cases hz : restrictZeroA U' G_step F ≠ ∅
    · refine (μ.mono fun _ _ h => h.2).trans ?_
      obtain ⟨hdt, hdn⟩ := hdiff_w hz
      cases useNodes
      · exact (hC (fun y hy => hgp.diff_card_le y (diffExpand_trunc_subset_nodes P.s _ _ ∅ hy))
          (fun y hy => hgp.diff_subset y (diffExpand_trunc_subset_nodes P.s _ _ ∅ hy))).trans
          (mul_le_mul_of_nonneg_left hdt hC0)
      · exact (hC hgp.diff_card_le hgp.diff_subset).trans (mul_le_mul_of_nonneg_left hdn hC0)
    · rw [μ.eq_zero fun _ _ h => hz h.1]
      cases useNodes <;> dsimp only [cond, γ₁] <;> positivity
  -- Combine the fiber, zero-list, and diffExpand bounds for `useNodes = false / true`.
  cases useNodes
  · have hfib_trunc_sub : ∀ y ∈ restrictFiberTrunc U' G_step P.s F,
        y ∈ restrictFiberNodes U' G_step P.s F := by
      intro y hy
      obtain ⟨A', hA', hyA⟩ := mem_biUnion.mp hy
      obtain ⟨B, hB0, rfl⟩ := mem_image.mp hyA
      exact mem_biUnion.mpr ⟨A', hA', mem_image.mpr
        ⟨B, posBranch_trunc_subset_nodes P.s _ hB0, rfl⟩⟩
    have h1 := (hC (fun y hy => hgp.fiber_card_le y (hfib_trunc_sub y hy))
      (fun y hy => hgp.fiber_subset y (hfib_trunc_sub y hy))).trans
      (mul_le_mul_of_nonneg_left hfib_t hC0)
    have h2 := (hC (fun y hy => hgp.zero_card_le y (posBranch_trunc_subset_nodes P.s _ hy))
      (fun y hy => hgp.zero_subset y (posBranch_trunc_subset_nodes P.s _ hy))).trans
      (mul_le_mul_of_nonneg_left hzero_t hC0)
    dsimp only [ApproxParams.restrTruncWeight, cond] at *
    linarith
  · have h1 := (hC hgp.fiber_card_le hgp.fiber_subset).trans
      (mul_le_mul_of_nonneg_left hfib_n hC0)
    have h2 := (hC hgp.zero_card_le hgp.zero_subset).trans
      (mul_le_mul_of_nonneg_left hzero_n hC0)
    dsimp only [ApproxParams.restrNodesWeight, cond] at *
    linarith

/-- `bernProb` bound for `RawBadEval` in the unplanted case (`E_X = ∅`). -/
private theorem oneStep_rawBadEval_unplanted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true) :
    bernProb (cliqueEdges U) P.p (fun G => RawBadEval prog P U st G ∅) ≤ δ_layer / 12 := by
  have hτ0 := hB.hτ0
  have hE := oneStep_rawBadEval_le prog hB.toParamsStepOK hval hgood
    (unpMeas U hB.hp0 hB.hp1) (by positivity) (by positivity)
    (fun _ hsub => unpMeas_eval_le hB.toParamsStepOK (P.rRawAt st.level) hsub)
    (fun k hke hne => oneGate_batches_bad_prob_le prog hB hval hlt hgood k hke hne
      (by simp : (∅ : Finset (Edge n)).card ≤ P.k.choose 2))
  have hbud := hB.hraw_eval_err st.level hlt
  dsimp only [unpMeas] at hE
  simp only [mul_assoc] at hE hbud
  exact hE.trans hbud

/-- Unplanted bound for `RestrBadEval` at one layer `ℓ < P.d` when `StepGood` holds. -/
private theorem oneStep_restrBadEval_unplanted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U U' : Finset (Fin n)} {G_ext G_step : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (hstep : StepGood prog P U U' G_step st) :
    bernProb (cliqueEdges U') P.p (fun G_in => RestrBadEval prog P U U' G_step st G_in ∅) ≤
      δ_layer / 12 := by
  have hE := oneStep_restrBad_le prog hB.toParamsStepOK hval hlt hgood hstep
    (unpMeas U' hB.hp0 hB.hp1) dnfEvalEv (by positivity)
    (fun _ hsub => unpMeas_eval_le hB.toParamsStepOK (widthAt P.s (st.level + 1)) hsub) false
  have hbud := hB.hrestr_eval_err st.level hlt
  dsimp only [unpMeas, dnfEvalEv, cond] at hE
  simp only [mul_assoc] at hE hbud
  exact hE.trans hbud

/-- Planted average of `oneGate_batches_bad_prob_le` over uniform `X ∈ U.powersetCard P.k`. -/
private theorem oneGate_batches_bad_planted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (k : Fin g) (heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1)
    (hne : (prog.lines k).op ≠ .not) :
    bernExpect (cliqueEdges U) P.p (fun G => cUProb U P.k fun X =>
      ∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
          (gateChildren prog st.wireApprox k)).nodes,
        ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ (P.rPosAt st.level) P.thresh
          (andRawItems P.s (gateChildren prog st.wireApprox k)) x).batches,
          ¬b.GoodOn G (cliqueEdges X)) ≤ P.batchCount n st.level * P.batchErr n st.level := by
  have hkU : P.k ≤ U.card := hval.k_le_card hgood
  have hch_pos : (0 : ℝ) < (U.card.choose P.k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkU)
  rw [← mul_le_mul_iff_right₀ hch_pos, ← bernExpect_mul_const]
  rw [bernExpect_congr fun G _ => cUProb_mul_choose_eq U P.k _, bernExpect_sum]
  calc ∑ X ∈ U.powersetCard P.k, bernExpect (cliqueEdges U) P.p (fun G =>
          @ite ℝ (∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level)
              P.thresh (gateChildren prog st.wireApprox k)).nodes,
            ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ (P.rPosAt st.level) P.thresh
              (andRawItems P.s (gateChildren prog st.wireApprox k)) x).batches,
              ¬b.GoodOn G (cliqueEdges X))
            (Classical.propDecidable _) 1 0)
      ≤ ∑ _X ∈ U.powersetCard P.k, (P.batchCount n st.level * P.batchErr n st.level) := by
          refine sum_le_sum fun X hX => ?_
          have hEXc : (cliqueEdges X).card ≤ P.k.choose 2 :=
            (card_cliqueEdges X).trans_le (by rw [(mem_powersetCard.mp hX).2])
          refine (bernExpect_congr fun G _ => ?_).trans_le
            (oneGate_batches_bad_prob_le prog hB hval hlt hgood k heq hne hEXc)
          by_cases h : ∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level)
              P.thresh (gateChildren prog st.wireApprox k)).nodes,
            ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ (P.rPosAt st.level) P.thresh
              (andRawItems P.s (gateChildren prog st.wireApprox k)) x).batches,
              ¬b.GoodOn G (cliqueEdges X) <;> simp [h]
    _ = (U.card.choose P.k : ℝ) * (P.batchCount n st.level * P.batchErr n st.level) := by
          rw [sum_const, card_powersetCard, nsmul_eq_mul]

/-- Combined planted bound for `RawBadEval ∨ RawBadSmall` on `U` at one layer `ℓ < P.d`. -/
private theorem oneStep_rawBad_planted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true) :
    bernExpect (cliqueEdges U) P.p (fun G => cUProb U P.k (fun X =>
      RawBadEval prog P U st G (cliqueEdges X) ∨
        RawBadSmall prog P U st G (cliqueEdges X))) ≤ δ_layer / 6 := by
  have hτ0 := hB.hτ0
  have hE := oneStep_rawBadEval_le prog hB.toParamsStepOK hval hgood
    (plMeas U P.k hB.hp0 hB.hp1) (by positivity) (by positivity)
    (fun hcard hsub => plMeas_dnf_le hB hlt.le (hval.k_le_card hgood) (hval.size_ge hgood) false
      hcard hsub)
    (fun k hke hne => oneGate_batches_bad_planted_le prog hB hval hlt hgood k hke hne)
  have hS := oneStep_rawDNF_le prog hB.toParamsStepOK hval hgood
    (plMeas U P.k hB.hp0 hB.hp1) (dnfHighPotEv P.k) (by positivity)
    (fun hcard hsub => plMeas_dnf_le hB hlt.le (hval.k_le_card hgood) (hval.size_ge hgood) true
      hcard hsub) true
  have hbudE := hB.hraw_eval_err st.level hlt
  have hbudS := hB.hraw_small_err st.level hlt
  have hsplit := (plMeas U P.k hB.hp0 hB.hp1).or_le
    (RawBadEval prog P U st) (RawBadSmall prog P U st)
  dsimp only [plMeas, cond, dnfHighPotEv] at hE hS hsplit
  change _ ≤ _ at hE
  have hS' : bernExpect (cliqueEdges U) P.p (fun G => cUProb U P.k (fun X =>
      RawBadSmall prog P U st G (cliqueEdges X))) ≤ _ := hS
  simp only [mul_assoc] at hE hS' hbudE hbudS
  linarith

/-- Combined planted bound for `RestrBadEval ∨ RestrBadSmall` on `(U', G_step)`. -/
private theorem oneStep_restrBad_planted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U U' : Finset (Fin n)} {G_ext G_step : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (hstep : StepGood prog P U U' G_step st) :
    bernExpect (cliqueEdges U') P.p (fun G_in => cUProb U' P.k (fun X =>
      RestrBadEval prog P U U' G_step st G_in (cliqueEdges X) ∨
        RestrBadSmall prog P U U' G_step st G_in (cliqueEdges X))) ≤ δ_layer / 6 := by
  have hE := oneStep_restrBad_le prog hB.toParamsStepOK hval hlt hgood hstep
    (plMeas U' P.k hB.hp0 hB.hp1) dnfEvalEv (by positivity)
    (fun hcard hsub => plMeas_dnf_le hB hlt hstep.k_le_card hstep.size_ge false hcard hsub) false
  have hS := oneStep_restrBad_le prog hB.toParamsStepOK hval hlt hgood hstep
    (plMeas U' P.k hB.hp0 hB.hp1) (dnfHighPotEv P.k) (by positivity)
    (fun hcard hsub => plMeas_dnf_le hB hlt hstep.k_le_card hstep.size_ge true hcard hsub) true
  have hbudE := hB.hrestr_eval_err st.level hlt
  have hbudS := hB.hrestr_small_err st.level hlt
  have hsplit := (plMeas U' P.k hB.hp0 hB.hp1).or_le
    (RestrBadEval prog P U U' G_step st) (RestrBadSmall prog P U U' G_step st)
  dsimp only [plMeas, cond, dnfEvalEv, dnfHighPotEv] at hE hS hsplit
  have hE' : bernExpect (cliqueEdges U') P.p (fun G_in => cUProb U' P.k (fun X =>
      RestrBadEval prog P U U' G_step st G_in (cliqueEdges X))) ≤ _ := hE
  have hS' : bernExpect (cliqueEdges U') P.p (fun G_in => cUProb U' P.k (fun X =>
      RestrBadSmall prog P U U' G_step st G_in (cliqueEdges X))) ≤ _ := hS
  simp only [mul_assoc] at hE' hS' hbudE hbudS
  linarith

end OneStepBounds

/-! ### Section 3: `BadUnplanted`, `BadPlanted`, and `d`-layer inductive accumulation -/

open scoped Classical in
/-- Trivial upper bound on a `0`/`1` indicator sum over `U'.powersetCard k`. -/
private theorem bernExpect_sum_ind_powersetCard_le_choose (U' : Finset (Fin n)) (k : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Q : Finset (Edge n) → Finset (Fin n) → Prop) :
    bernExpect (cliqueEdges U') p (fun G_in =>
      ∑ X ∈ U'.powersetCard k, if Q G_in X then (1 : ℝ) else 0) ≤ (U'.card.choose k : ℝ) := by
  calc _ ≤ bernExpect (cliqueEdges U') p (fun _ => (U'.card.choose k : ℝ)) :=
        bernExpect_le_bernExpect hp0 hp1 fun G_in _ =>
          (sum_le_sum (g := fun _ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num).trans_eq
            (by rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_one])
    _ = (U'.card.choose k : ℝ) := bernExpect_const _ _ _

section MultiStep

variable {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)

/-- Combined unplanted error predicate on `(G_ext, G_in, st)`. -/
@[expose] def BadUnplanted (G_ext G_in : Finset (Edge n)) (st : ApproxState n g) : Prop :=
  st.allGood = false ∨ ¬AllAgree prog G_ext G_in ∅ st

/-- Combined planted error predicate on `(G_ext, G_in, X, st)`. -/
@[expose] def BadPlanted (k : ℕ) (G_ext G_in : Finset (Edge n)) (X : Finset (Fin n))
    (st : ApproxState n g) : Prop :=
  st.allGood = false ∨ ¬AllAgree prog G_ext G_in (cliqueEdges X) st ∨
    ¬AllSmall prog k G_in (cliqueEdges X) st

open scoped Classical in
/-- Unified one-layer error decomposition covering both unplanted (`scale = 1`, `W _ = 1`) and
planted (`scale = P.q ^ P.k`, `W U = U.card.choose P.k`) error functionals. -/
private theorem oneStep_layerErr_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    {scale sgB rawB cRestr err : ℝ}
    (W : Finset (Fin n) → ℝ)
    (bad : Finset (Fin n) → Finset (Edge n) → ApproxState n g → ℝ)
    (prevStep rawStep restrRate : Finset (Fin n) → Finset (Edge n) → ℝ)
    (hW0 : ∀ U', 0 ≤ W U')
    (hW_exp : bernExpect U P.q W = scale * W U)
    (hcRestr0 : 0 ≤ cRestr)
    (herr_nn : 0 ≤ err)
    (herr_ge : sgB + rawB + cRestr * (scale * W U) ≤ err)
    (hbad_le : ∀ U' G_step,
      bad U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st) ≤ W U')
    (hbad_false : st.allGood = false → bad U G_ext st = W U)
    (hprev0 : ∀ U' G_step, 0 ≤ prevStep U' G_step)
    (hraw0 : ∀ U' G_step, 0 ≤ rawStep U' G_step)
    (hcov_sg : st.allGood = true → ∀ U' ⊆ U, ∀ G_step ⊆ cliqueEdges U \ cliqueEdges U',
      StepGood prog P U U' G_step st →
      bad U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st) ≤
        prevStep U' G_step + rawStep U' G_step + W U' * restrRate U' G_step)
    (hprev_col : bernExpect U P.q (fun U' =>
      bernExpect (cliqueEdges U \ cliqueEdges U') P.p (prevStep U')) = scale * bad U G_ext st)
    (hsg_b : st.allGood = true → bernExpect U P.q (fun U' => W U' *
      bernProb (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => ¬StepGood prog P U U' G_step st)) ≤ sgB)
    (hraw_b : st.allGood = true → bernExpect U P.q (fun U' =>
      bernExpect (cliqueEdges U \ cliqueEdges U') P.p (rawStep U')) ≤ rawB)
    (hrestr_b : st.allGood = true → ∀ U' G_step, StepGood prog P U U' G_step st →
      restrRate U' G_step ≤ cRestr) :
    bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p (fun G_step =>
      bad U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st))) ≤
      scale * bad U G_ext st + err := by
  by_cases hgood : st.allGood = true
  · -- Good state: split each `(U', G_step)` by `StepGood` and sum the four error expectations.
    have hm1 : bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => bad U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st))) ≤
        bernExpect U P.q (fun U' => W U' * bernProb (cliqueEdges U \ cliqueEdges U') P.p
          (fun G_step => ¬StepGood prog P U U' G_step st)) +
        bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p (prevStep U')) +
        bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p (rawStep U')) +
        bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p (fun G_step =>
          if StepGood prog P U U' G_step st then W U' * restrRate U' G_step else 0)) := by
      have hcov : ∀ U' ⊆ U, ∀ G_step ⊆ cliqueEdges U \ cliqueEdges U',
          bad U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st) ≤
          W U' * (if ¬StepGood prog P U U' G_step st then (1 : ℝ) else 0) +
          prevStep U' G_step + rawStep U' G_step +
          (if StepGood prog P U U' G_step st then W U' * restrRate U' G_step else 0) := by
        intro U' hU' G_step hGstep
        by_cases hsg : StepGood prog P U U' G_step st
        · simp only [hsg, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
          exact hcov_sg hgood U' hU' G_step hGstep hsg
        · simp only [hsg, not_false_eq_true, ↓reduceIte, mul_one, add_zero]
          linarith only [hbad_le U' G_step, hprev0 U' G_step, hraw0 U' G_step]
      have h := bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' hU' =>
        bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_step hGstep => hcov U' hU' G_step hGstep
      simp_rw [bernExpect_add, bernExpect_mul_const] at h
      exact h.trans_eq (by
        congr 3
        refine bernExpect_congr fun U' _ => congrArg (W U' * ·) ?_
        unfold bernProb
        exact bernExpect_congr fun G_step _ => by
          by_cases hsg : StepGood prog P U U' G_step st <;> simp [hsg])
    -- Bound the guarded restriction term pointwise by `cRestr * W U'`.
    have hrestr_exp : bernExpect U P.q (fun U' =>
        bernExpect (cliqueEdges U \ cliqueEdges U') P.p (fun G_step =>
          if StepGood prog P U U' G_step st then W U' * restrRate U' G_step else 0)) ≤
        cRestr * (scale * W U) :=
      (bernExpect_le_bernExpect hB.hq0 hB.hq1 (g := fun U' => cRestr * W U') fun U' _ =>
        (bernExpect_le_bernExpect hB.hp0 hB.hp1 (g := fun _ => cRestr * W U') fun G_step _ => by
          split_ifs with hsg
          · rw [mul_comm (W U')]
            exact mul_le_mul_of_nonneg_right (hrestr_b hgood U' G_step hsg) (hW0 U')
          · exact mul_nonneg hcRestr0 (hW0 U')).trans_eq (bernExpect_const _ _ _)).trans_eq
        (by rw [bernExpect_mul_const, hW_exp])
    linarith only [hm1, hprev_col, hsg_b hgood, hraw_b hgood, hrestr_exp, herr_ge]
  · -- Already-failed state (`allGood = false`): trivial cap `bad ≤ W U'` averages to `scale * W U`.
    rw [hbad_false (Bool.eq_false_iff.mpr hgood)]
    have hle : bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => bad U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st))) ≤
        scale * W U :=
      (bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' _ =>
        (bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_step _ =>
          hbad_le U' G_step).trans_eq (bernExpect_const _ _ _)).trans_eq hW_exp
    linarith only [hle, herr_nn]

/-- Unified `m`-layer induction for `layerExpect` given a one-step bound with vertex-weight
scaling `scale ∈ [0, 1]` and per-layer budgets `c₁`, `c₂`. -/
private theorem multiStep_layerErr_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {scale c₁ c₂ : ℝ} (hscale0 : 0 ≤ scale) (hscale1 : scale ≤ 1) (hc₂0 : 0 ≤ c₂)
    (W : Finset (Fin n) → ℝ) (hW_exp : ∀ U, bernExpect U P.q W = scale * W U)
    (bad : Finset (Fin n) → Finset (Edge n) → ApproxState n g → ℝ)
    (hstep : ∀ {U G_ext st}, StateValid prog P U G_ext st → st.level < P.d →
      bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p (fun G_step =>
        bad U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st))) ≤
      scale * bad U G_ext st + c₁ * (scale * W U) + c₂)
    (m : ℕ) {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hm : st.level + m ≤ P.d) :
    layerExpect (stepApproxState prog P) m P.p P.q U G_ext st bad ≤
      scale ^ m * bad U G_ext st + (m : ℝ) * (c₁ * (scale ^ m * W U) + c₂) := by
  induction m generalizing U G_ext st with
  | zero => simp [layerExpect]
  | succ m ih =>
    have hlt : st.level < P.d := by omega
    simp only [layerExpect]
    -- Apply the inductive hypothesis inside the first layer, then simplify the outer expectation.
    have h1 : bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p
        (fun G_step => layerExpect (stepApproxState prog P) m P.p P.q U' (G_ext ∪ G_step)
          (stepApproxState prog P U U' G_ext G_step st) bad)) ≤
        scale ^ m * bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p
          (fun G_step => bad U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st))) +
        (m : ℝ) * (c₁ * (scale ^ (m + 1) * W U) + c₂) := by
      refine (bernExpect_le_bernExpect hB.hq0 hB.hq1 fun U' hU' =>
        bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_step hGstep =>
          ih (stepApproxState_valid prog hB.toParamsStepOK hU' hGstep hval hlt)
            (by
              rw [stepApproxState_level]
              omega)).trans (le_of_eq ?_)
      simp_rw [bernExpect_add, bernExpect_mul_const, bernExpect_const]
      rw [bernExpect_add, bernExpect_mul_const, bernExpect_mul_const, bernExpect_const,
        hW_exp U, pow_succ']
      ring
    -- Apply the one-step bound `hstep` scaled by `scale ^ m ≤ 1`.
    have hmul := mul_le_mul_of_nonneg_left (hstep hval hlt) (pow_nonneg hscale0 m)
    have hsc_c₂ : scale ^ m * c₂ ≤ c₂ :=
      mul_le_of_le_one_left hc₂0 (pow_le_one₀ hscale0 hscale1)
    have hpow : scale ^ m * scale = scale ^ (m + 1) := (pow_succ _ _).symm
    have hrew : scale ^ m * (scale * bad U G_ext st + c₁ * (scale * W U) + c₂) =
        scale ^ (m + 1) * bad U G_ext st + c₁ * (scale ^ (m + 1) * W U) + scale ^ m * c₂ := by
      rw [← hpow]
      ring
    rw [hrew] at hmul
    cast_linarith only [h1, hmul, hsc_c₂]

open scoped Classical in
/-- Single-layer unplanted error bound for `multiStep_unplanted_le`. -/
private theorem oneStep_unplanted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) :
    bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => bernProb (cliqueEdges U') P.p
        (fun G_in => BadUnplanted prog (G_ext ∪ G_step) G_in
          (stepApproxState prog P U U' G_ext G_step st)))) ≤
      bernProb (cliqueEdges U) P.p (fun G_in => BadUnplanted prog G_ext G_in st) +
        δ_layer / 3 := by
  have hcollapse : ∀ Q : Finset (Edge n) → Prop,
      bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p (fun G_step =>
        bernProb (cliqueEdges U') P.p (fun G_in => Q (G_step ∪ G_in)))) =
      bernProb (cliqueEdges U) P.p Q := fun Q => by
    unfold bernProb
    exact (bernExpect_congr fun U' hU' =>
      bernExpect_cliqueEdges_sdiff_union hU' P.p fun G => if Q G then 1 else 0).trans
      (bernExpect_const _ _ _)
  have h := oneStep_layerErr_le prog hB (scale := 1) (sgB := δ_layer / 6) (rawB := δ_layer / 12)
    (cRestr := δ_layer / 12) (err := δ_layer / 3) (W := fun _ => 1)
    (bad := fun U' G' st' =>
      bernProb (cliqueEdges U') P.p (fun G_in => BadUnplanted prog G' G_in st'))
    (prevStep := fun U' G_step =>
      bernProb (cliqueEdges U') P.p (fun G_in => BadUnplanted prog G_ext (G_step ∪ G_in) st))
    (rawStep := fun U' G_step =>
      bernProb (cliqueEdges U') P.p (fun G_in => RawBadEval prog P U st (G_step ∪ G_in) ∅))
    (restrRate := fun U' G_step =>
      bernProb (cliqueEdges U') P.p (fun G_in => RestrBadEval prog P U U' G_step st G_in ∅))
    (fun _ => zero_le_one) (by simp [bernExpect_const]) (by linarith only [hB.hδ_pos])
    (by linarith only [hB.hδ_pos]) (by linarith only)
    (fun U' _ => bernProb_le_one _ hB.hp0 hB.hp1 _)
    (fun hf => (bernProb_congr fun _ _ => by simp [BadUnplanted, hf]).trans (bernProb_true _ _))
    (fun U' _ => bernProb_nonneg _ hB.hp0 hB.hp1 _)
    (fun U' _ => bernProb_nonneg _ hB.hp0 hB.hp1 _)
    (fun hgood U' hU' G_step hGstep hsg => by
      rw [one_mul]
      have h1 := bernProb_or_le (cliqueEdges U') hB.hp0 hB.hp1
        (fun G_in => BadUnplanted prog G_ext (G_step ∪ G_in) st)
        (fun G_in => RawBadEval prog P U st (G_step ∪ G_in) ∅ ∨
          RestrBadEval prog P U U' G_step st G_in ∅)
      have h2 := bernProb_or_le (cliqueEdges U') hB.hp0 hB.hp1
        (fun G_in => RawBadEval prog P U st (G_step ∪ G_in) ∅)
        (fun G_in => RestrBadEval prog P U U' G_step st G_in ∅)
      refine (bernProb_mono hB.hp0 hB.hp1 fun G_in hGin hbad => ?_).trans
        (h1.trans (by linarith only [h2]))
      rcases hbad with hf | hna
      · have htrue :=
          (stepApproxState_allGood_eq_true_iff prog P U U' G_ext G_step st).mpr ⟨hgood, hsg⟩
        rw [htrue] at hf
        cases hf
      · exact (em _).elim (fun ha => (em _).elim (fun hr => Or.inr (Or.inl hr)) fun hr =>
          (em _).elim (fun hre => Or.inr (Or.inr hre)) fun hre =>
            absurd (step_allAgree_of_not_bad prog hB.toParamsStepOK hU' hGstep hGin
              (empty_subset _) hval hgood ha hr hre) hna) (fun ha => Or.inl (Or.inr ha)))
    (by
      rw [one_mul]
      exact hcollapse (fun G => BadUnplanted prog G_ext G st))
    (fun hgood => by simpa only [one_mul] using oneStep_not_stepGood_prob_le prog hB hval hlt hgood)
    (fun hgood => (hcollapse (fun G => RawBadEval prog P U st G ∅)).trans_le
      (oneStep_rawBadEval_unplanted_le prog hB hval hlt hgood))
    (fun hgood _ _ hsg => oneStep_restrBadEval_unplanted_le prog hB hval hlt hgood hsg)
  simpa only [one_mul] using h

open scoped Classical in
/-- Multi-layer unplanted error accumulation over `m` steps starting from `(U, G_ext, st)`. -/
theorem multiStep_unplanted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    (m : ℕ) {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hm : st.level + m ≤ P.d) :
    layerExpect (stepApproxState prog P) m P.p P.q U G_ext st
        (fun U_f G_f st_f => bernProb (cliqueEdges U_f) P.p
          (fun G_in => BadUnplanted prog G_f G_in st_f)) ≤
      bernProb (cliqueEdges U) P.p (fun G_in => BadUnplanted prog G_ext G_in st) +
        (m : ℝ) * (δ_layer / 3) := by
  have h := multiStep_layerErr_le prog hB (scale := 1) (c₁ := 0) (c₂ := δ_layer / 3)
    zero_le_one le_rfl (by linarith only [hB.hδ_pos]) (fun _ => 1)
    (fun U' => by simp [bernExpect_const])
    (fun U' G' st' => bernProb (cliqueEdges U') P.p (fun G_in => BadUnplanted prog G' G_in st'))
    (fun hval' hlt' => by simpa only [one_mul, zero_mul, add_zero] using
      oneStep_unplanted_le prog hB hval' hlt')
    m hval hm
  simpa only [one_pow, one_mul, zero_mul, zero_add] using h

open scoped Classical in
/-- Single-layer planted error bound for `multiStep_planted_le`. -/
private theorem oneStep_planted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) :
    bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p
      (fun G_step => bernExpect (cliqueEdges U') P.p (fun G_in =>
        ∑ X ∈ U'.powersetCard P.k,
          if BadPlanted prog P.k (G_ext ∪ G_step) G_in X
            (stepApproxState prog P U U' G_ext G_step st) then (1 : ℝ) else 0))) ≤
      P.q ^ P.k * bernExpect (cliqueEdges U) P.p (fun G_in =>
          ∑ X ∈ U.powersetCard P.k,
            if BadPlanted prog P.k G_ext G_in X st then (1 : ℝ) else 0) +
        (5 / 12 * δ_layer) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) +
        (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)) := by
  have hcol : ∀ f : Finset (Edge n) → Finset (Fin n) → ℝ,
      bernExpect U P.q (fun U' => bernExpect (cliqueEdges U \ cliqueEdges U') P.p (fun G_step =>
        bernExpect (cliqueEdges U') P.p (fun G_in =>
          ∑ X ∈ U'.powersetCard P.k, f (G_step ∪ G_in) X))) =
      P.q ^ P.k * bernExpect (cliqueEdges U) P.p (fun G_in =>
        ∑ X ∈ U.powersetCard P.k, f G_in X) := fun f => by
    simpa only [layerExpect, empty_union, pow_one] using
      layerExpect_planted (stepApproxState prog P) 1 P.k P.p P.q U ∅ st f
  have hδ0 := hB.hδ_pos
  have hq0 := hB.hq0
  let RawBad : Finset (Edge n) → Finset (Fin n) → Prop := fun G X =>
    RawBadEval prog P U st G (cliqueEdges X) ∨ RawBadSmall prog P U st G (cliqueEdges X)
  let RestrBad : Finset (Fin n) → Finset (Edge n) → Finset (Edge n) → Finset (Fin n) → Prop :=
    fun U' G_step G_in X => RestrBadEval prog P U U' G_step st G_in (cliqueEdges X) ∨
      RestrBadSmall prog P U U' G_step st G_in (cliqueEdges X)
  have h := oneStep_layerErr_le prog hB (scale := P.q ^ P.k)
    (sgB := (δ_layer / 12) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) +
      (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)))
    (rawB := (δ_layer / 6) * (P.q ^ P.k * (U.card.choose P.k : ℝ)))
    (cRestr := δ_layer / 6)
    (err := (5 / 12 * δ_layer) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) +
      (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)))
    (W := fun U' => (U'.card.choose P.k : ℝ))
    (bad := fun U' G' st' => bernExpect (cliqueEdges U') P.p (fun G_in =>
      ∑ X ∈ U'.powersetCard P.k, if BadPlanted prog P.k G' G_in X st' then (1 : ℝ) else 0))
    (prevStep := fun U' G_step => bernExpect (cliqueEdges U') P.p (fun G_in =>
      ∑ X ∈ U'.powersetCard P.k,
        if BadPlanted prog P.k G_ext (G_step ∪ G_in) X st then (1 : ℝ) else 0))
    (rawStep := fun U' G_step => bernExpect (cliqueEdges U') P.p (fun G_in =>
      ∑ X ∈ U'.powersetCard P.k, if RawBad (G_step ∪ G_in) X then (1 : ℝ) else 0))
    (restrRate := fun U' G_step => bernExpect (cliqueEdges U') P.p (fun G_in =>
      cUProb U' P.k fun X => RestrBad U' G_step G_in X))
    (fun _ => Nat.cast_nonneg _) (bernExpect_choose U P.k P.q) (by positivity) (by positivity)
    (by linarith only)
    (fun U' _ => bernExpect_sum_ind_powersetCard_le_choose U' P.k hB.hp0 hB.hp1 _)
    (fun hf => (bernExpect_congr (g := fun _ => (U.card.choose P.k : ℝ)) fun _ _ => by
      simp [BadPlanted, hf]).trans (bernExpect_const _ _ _))
    (fun _ _ => bernExpect_nonneg hB.hp0 hB.hp1 fun _ _ =>
      sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl)
    (fun _ _ => bernExpect_nonneg hB.hp0 hB.hp1 fun _ _ =>
      sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl)
    (fun hgood U' hU' G_step hGstep hsg => by
      -- On good steps, `BadPlanted` at `ℓ + 1` implies prior bad, `RawBad`, or `RestrBad`.
      rw [← bernExpect_mul_const, bernExpect_congr fun G_in _ => cUProb_mul_choose_eq U' P.k _,
        ← bernExpect_add, ← bernExpect_add]
      refine bernExpect_le_bernExpect hB.hp0 hB.hp1 fun G_in hGin => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun X hX => ?_
      have hEX : cliqueEdges X ⊆ cliqueEdges U' := cliqueEdges_mono (mem_powersetCard.mp hX).1
      by_cases h1 : BadPlanted prog P.k (G_ext ∪ G_step) G_in X
          (stepApproxState prog P U U' G_ext G_step st)
      · have h234 : BadPlanted prog P.k G_ext (G_step ∪ G_in) X st ∨
            RawBad (G_step ∪ G_in) X ∨ RestrBad U' G_step G_in X := by
          by_contra h
          dsimp only [RawBad, RestrBad] at h
          push Not at h
          rcases h with ⟨h2, ⟨h3e, h3s⟩, ⟨h4e, h4s⟩⟩
          rcases h1 with hf | hna | hns
          · have htrue :=
              (stepApproxState_allGood_eq_true_iff prog P U U' G_ext G_step st).mpr ⟨hgood, hsg⟩
            rw [htrue] at hf
            cases hf
          · exact hna (step_allAgree_of_not_bad prog hB.toParamsStepOK hU' hGstep hGin
              hEX hval hgood (not_not.mp fun ha => h2 (Or.inr (Or.inl ha))) h3e h4e)
          · exact hns (step_allSmall_of_not_bad prog hB.toParamsStepOK hEX hval hgood
              (not_not.mp fun hs => h2 (Or.inr (Or.inr hs))) h3e h3s h4s)
        rcases h234 with h2 | h3 | h4
        · simp only [h1, h2, ↓reduceIte]
          refine le_add_of_le_of_nonneg (le_add_of_nonneg_right ?_) ?_ <;> (split_ifs <;> norm_num)
        · simp only [h1, h3, ↓reduceIte]
          refine le_add_of_le_of_nonneg (le_add_of_nonneg_left ?_) ?_ <;> (split_ifs <;> norm_num)
        · simp only [h1, h4, ↓reduceIte]
          exact le_add_of_nonneg_left
            (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
      · simp only [h1, ↓reduceIte]
        exact add_nonneg (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
          (by split_ifs <;> norm_num))
    (hcol fun G X => if BadPlanted prog P.k G_ext G X st then (1 : ℝ) else 0)
    (fun hgood => oneStep_not_stepGood_plant_le prog hB hval hlt hgood)
    (fun hgood => by
      calc bernExpect U P.q (fun U' =>
              bernExpect (cliqueEdges U \ cliqueEdges U') P.p (fun G_step =>
              bernExpect (cliqueEdges U') P.p (fun G_in =>
                ∑ X ∈ U'.powersetCard P.k, if RawBad (G_step ∪ G_in) X then (1 : ℝ) else 0)))
          = P.q ^ P.k * bernExpect (cliqueEdges U) P.p (fun G =>
              ∑ X ∈ U.powersetCard P.k, if RawBad G X then (1 : ℝ) else 0) :=
            hcol fun G X => if RawBad G X then (1 : ℝ) else 0
        _ = P.q ^ P.k * ((U.card.choose P.k : ℝ) *
              bernExpect (cliqueEdges U) P.p (fun G => cUProb U P.k fun X => RawBad G X)) := by
            rw [bernExpect_congr fun G _ => (sum_congr rfl fun _ _ => by split_ifs <;> rfl).trans
                (cUProb_mul_choose_eq U P.k fun X => RawBad G X).symm,
              bernExpect_mul_const]
        _ ≤ P.q ^ P.k * ((U.card.choose P.k : ℝ) * (δ_layer / 6)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (oneStep_rawBad_planted_le prog hB hval hlt hgood)
                (Nat.cast_nonneg _))
              (pow_nonneg hB.hq0 _)
        _ = (δ_layer / 6) * (P.q ^ P.k * (U.card.choose P.k : ℝ)) := by ring)
    (fun hgood _ _ hsg => oneStep_restrBad_planted_le prog hB hval hlt hgood hsg)
  linarith only [h]

open scoped Classical in
/-- Multi-layer planted error accumulation over `m` steps starting from `(U, G_ext, st)`. -/
theorem multiStep_planted_le {P : ApproxParams} {δ_layer : ℝ}
    (hB : ParamsLayerBudget n (prog.cost Unbounded.andOrCost) P δ_layer)
    (m : ℕ) {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hm : st.level + m ≤ P.d) :
    layerExpect (stepApproxState prog P) m P.p P.q U G_ext st
        (fun U_f G_f st_f => bernExpect (cliqueEdges U_f) P.p (fun G_in =>
          ∑ X ∈ U_f.powersetCard P.k,
            if BadPlanted prog P.k G_f G_in X st_f then (1 : ℝ) else 0)) ≤
      (P.q ^ P.k) ^ m * bernExpect (cliqueEdges U) P.p (fun G_in =>
          ∑ X ∈ U.powersetCard P.k,
            if BadPlanted prog P.k G_ext G_in X st then (1 : ℝ) else 0) +
        (m : ℝ) * ((5 / 12 * δ_layer) * ((P.q ^ P.k) ^ m * (U.card.choose P.k : ℝ)) +
          (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ))) := by
  have hδ0 := hB.hδ_pos
  have hq0 := hB.hq0
  exact multiStep_layerErr_le prog hB (scale := P.q ^ P.k) (c₁ := 5 / 12 * δ_layer)
    (c₂ := (δ_layer / 12) * ((P.q ^ P.k) ^ P.d * (n.choose P.k : ℝ)))
    (pow_nonneg hq0 _) (pow_le_one₀ hq0 hB.hq1) (by positivity)
    (fun U' => (U'.card.choose P.k : ℝ)) (fun U' => bernExpect_choose U' P.k P.q)
    (fun U' G' st' => bernExpect (cliqueEdges U') P.p (fun G_in =>
      ∑ X ∈ U'.powersetCard P.k, if BadPlanted prog P.k G' G_in X st' then (1 : ℝ) else 0))
    (fun hval' hlt' => oneStep_planted_le prog hB hval' hlt') m hval hm

end MultiStep

end Cslib.Circuits.Boolean.RossmanClique
