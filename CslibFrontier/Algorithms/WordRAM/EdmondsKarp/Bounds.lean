/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Core
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Internal
import CslibFrontier.Algorithms.WordRAM.ResidualBfs.Semantics
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Internal subroutine cost, admissibility, frame, accumulator bounds, and BFS semantics

Memory-operation counts, `ValidHistory`, preservation frames, cut-accumulator bounds,
residual-graph breadth-first search semantics (`MatLoaded`, `FlowStored`, `readResCap_spec`,
`bfsProg_spec`), `clientEval` (used by `Spec`), and shared uniform-reduction helpers
(`step_bound_of_cost_le`, `ekCost_three_mul_le`, `rowMajor_update_eq`) for
`Cslib.Algorithms.WordRAM.EdmondsKarp`. Imported privately by
`CslibFrontier.Algorithms.WordRAM.EdmondsKarp.{Spec,UniformFlow,UniformBipartite,
UniformVertexSeparator}` and `CslibFrontier.Algorithms.WordRAM.MatroidIntersection.Search`.
-/

public section

namespace Cslib.Algorithms.WordRAM.EdmondsKarp.Internal

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

attribute [local client_simps] runClient_read runClient_write

/-! ### Memory-operation counts -/

private theorem memoryCost_bfsInnerStep_le (d : ((Ctx × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (bfsInnerStep d) s ≤ 6 := by
  prog_cost [bfsInnerStep, ResidualBfs.visitNeighbor, readResCap]

/-- Number of `x < n` (as `Fin n`) with `lo ≤ x` satisfying `P`, split at `x = lo`. -/
private theorem card_filter_ge_split {n lo : ℕ} (hlo : lo < n) (P : Fin n → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun x : Fin n => lo ≤ x.val ∧ P x).card =
      (Finset.univ.filter fun x : Fin n => lo + 1 ≤ x.val ∧ P x).card +
        if P ⟨lo, hlo⟩ then 1 else 0 := by
  by_cases hP : P ⟨lo, hlo⟩
  · have h : (Finset.univ.filter fun x : Fin n => lo ≤ x.val ∧ P x) =
        insert ⟨lo, hlo⟩ (Finset.univ.filter fun x : Fin n => lo + 1 ≤ x.val ∧ P x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      grind
    rw [h, Finset.card_insert_of_notMem (by simp), ite_eq_left hP]
  · have h : (Finset.univ.filter fun x : Fin n => lo ≤ x.val ∧ P x) =
        Finset.univ.filter fun x : Fin n => lo + 1 ≤ x.val ∧ P x := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      grind
    simp only [h, ite_eq_right hP, Nat.add_zero]

/-- Number of vertices at distance at least `lo` in `t`, split at distance exactly `lo`. -/
private theorem card_dist_ge_split (c : Ctx) (lo : ℕ) (t : Memory.State) :
    (Finset.univ.filter fun x : Fin c.n => lo ≤ t.mem (distAddr c x.val)).card =
      (Finset.univ.filter fun x : Fin c.n => lo + 1 ≤ t.mem (distAddr c x.val)).card +
        (Finset.univ.filter fun x : Fin c.n => t.mem (distAddr c x.val) = lo).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ _ _ => by omega)]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  omega

/-- One layer of the search costs at most `1 + n` plus `6 n` per vertex expanded, the vertices at
distance exactly `layer`. -/
private theorem memoryCost_bfsLayerStep_le (c : Ctx) (layer : ℕ) (hl : layer + 1 < c.n)
    (t : Memory.State) :
    memoryCost (bfsLayerStep (c, layer)) t ≤
      1 + c.n + 6 * c.n *
        (Finset.univ.filter fun x : Fin c.n => t.mem (distAddr c x.val) = layer).card := by
  prog_cost [bfsLayerStep, ResidualBfs.visitLayer, StateTransitionSpec.clientState, runClient_read]
  have hmid := memoryCost_iterate_le_potential bfsMidStep (c, layer)
    (fun j (u : ℕ) t' => u + j = c.n ∧ DistRel c layer t t')
    (fun u t' => 6 * c.n *
      (Finset.univ.filter fun x : Fin c.n => u ≤ x.val ∧ t'.mem (distAddr c x.val) = layer).card)
    1 ?_ c.n 0 t ⟨Nat.zero_add _, DistRel.refl c layer t⟩
  · simp only [Nat.zero_le, true_and] at hmid
    omega
  intro j u t' ⟨hsum, hrel⟩
  have hu : u < c.n := by omega
  have hstep_rel := bfsMidStep_rel c layer u t'
  rw [clientResult_bfsMidStep]
  refine ⟨⟨by omega, hrel.trans hstep_rel⟩, ?_⟩
  set t'' := (Memory.spec 0).clientState t' (bfsMidStep ((c, layer), u))
  have hcnt : (Finset.univ.filter fun x : Fin c.n =>
      u + 1 ≤ x.val ∧ t''.mem (distAddr c x.val) = layer) =
      Finset.univ.filter fun x : Fin c.n => u + 1 ≤ x.val ∧ t'.mem (distAddr c x.val) = layer := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := hstep_rel x.val x.isLt
    grind
  have hcost : memoryCost (bfsMidStep ((c, layer), u)) t' ≤
      1 + if t'.mem (distAddr c u) = layer then 6 * c.n else 0 := by
    have hin := memoryCost_iterate_le_of bfsInnerStep 6 ((c, layer), u)
      (fun v t3 => memoryCost_bfsInnerStep_le _ t3) c.n 0 t'
    prog_cost [bfsMidStep, ResidualBfs.visitVertex, StateTransitionSpec.clientState,
      runClient_read, clientResult_read]
  rw [hcnt, card_filter_ge_split hu (fun x : Fin c.n => t'.mem (distAddr c x.val) = layer)]
  change _ + _ ≤ 1 + 6 * c.n * (_ + if t'.mem (distAddr c u) = layer then 1 else 0)
  split_ifs at hcost ⊢ <;> rw [Nat.mul_add] <;> omega

/-- A complete residual search uses at most eight times the squared successor of the vertex count
in memory operations. -/
theorem memoryCost_bfsProg_le (d : Ctx × ℕ) (s : Memory.State) :
    memoryCost (bfsProg d) s ≤ 8 * (d.1.n + 1) ^ 2 := by
  obtain ⟨c, src⟩ := d
  prog_cost [bfsProg, ResidualBfs.search]
  have hfill := memoryCost_fillConstProg_le (distAddr c 0) c.n c.n s
  set t₀ := (Memory.spec 0).clientState _ (Memory.write (predAddr c src) src)
  have hlayers := memoryCost_iterate_le_potential bfsLayerStep c
    (fun j (layer : ℕ) _ => layer + j = c.n - 1)
    (fun layer t' => 6 * c.n *
      (Finset.univ.filter fun x : Fin c.n => layer ≤ t'.mem (distAddr c x.val)).card)
    (1 + c.n) ?_ (c.n - 1) 0 t₀ (Nat.zero_add _)
  · have hcard : (Finset.univ.filter fun x : Fin c.n => 0 ≤ t₀.mem (distAddr c x.val)).card ≤ c.n :=
      (Finset.card_le_univ _).trans (by simp)
    have h1 := Nat.mul_le_mul_left (6 * c.n) hcard
    have h2 : (1 + c.n) * (c.n - 1) ≤ (c.n + 1) * c.n := Nat.mul_le_mul (by omega) (Nat.sub_le _ _)
    nlinarith
  intro j layer t' hsum
  have hl : layer + 1 < c.n := by omega
  rw [clientResult_bfsLayerStep]
  refine ⟨by omega, ?_⟩
  have hcost := memoryCost_bfsLayerStep_le c layer hl t'
  have hrel := bfsLayerStep_rel c layer t'
  set t'' := (Memory.spec 0).clientState t' (bfsLayerStep (c, layer))
  have hsame : (Finset.univ.filter fun x : Fin c.n => layer + 1 ≤ t''.mem (distAddr c x.val)) =
      Finset.univ.filter fun x : Fin c.n => layer + 1 ≤ t'.mem (distAddr c x.val) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := hrel x.val x.isLt
    grind
  rw [hsame, card_dist_ge_split c layer t', Nat.mul_add]
  omega

private theorem memoryCost_bnStep_le (d : Ctx × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (bnStep d) s ≤ 5 := by
  prog_cost [bnStep, readResCap]

private theorem memoryCost_augStep_le (d : (Ctx × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (augStep d) s ≤ 6 := by
  prog_cost [augStep]

theorem memoryCost_roundStep_le (d : (Ctx × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (roundStep d) s ≤ 13 * (let ((c, _), _) := d; c.n + 1) ^ 2 := by
  rcases d with ⟨⟨c, ⟨src, snk⟩⟩, flag⟩
  have hbfs := memoryCost_bfsProg_le (c, src)
  have hbn (dt : ℕ) (t : Memory.State) :=
    memoryCost_iterate_le_of bnStep 5 c (fun _ _ => memoryCost_bnStep_le _ _) dt
      (snk, 2 * c.capBound) t
  have haug (δ dt : ℕ) (t : Memory.State) :=
    memoryCost_iterate_le_of augStep 6 (c, δ) (fun _ _ => memoryCost_augStep_le _ _) dt snk t
  have hstep : memoryCost (roundStep ((c, (src, snk)), flag)) s ≤
      1 + (8 * (c.n + 1) ^ 2 + (1 + 11 * c.n)) := by
    rw [roundStep]
    refine memoryCost_bind_le (memoryCost_read _ _).le fun _ t1 =>
      memoryCost_ite_le (memoryCost_bind_le (hbfs t1) fun _ t2 =>
        memoryCost_bind_le (memoryCost_read _ _).le fun dt t3 => ?_) (Nat.zero_le _)
    rw [memoryCost_ite]
    split_ifs with hdt
    · exact le_trans (memoryCost_bind_le (hbn dt t3) fun r t4 =>
        memoryCost_bind_le (haug r.2 dt t4) fun _ t5 => (memoryCost_pure _ t5).le) (by omega)
    · exact Nat.zero_le _
  nlinarith [Nat.le_mul_self c.n]

theorem memoryCost_cutOuterStep_le (d : Ctx × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (cutOuterStep d) s ≤ 1 + 2 * d.1.n := by
  have hin : ∀ va t, memoryCost (cutInnerStep ((d.1, d.2.1), va)) t ≤ 2 := fun _ _ => by
    prog_cost [cutInnerStep]
  rw [cutOuterStep]
  refine le_trans (memoryCost_bind_le (memoryCost_read _ _).le fun _ t1 =>
    memoryCost_ite_le (memoryCost_bind_le
      (memoryCost_iterate_le_of cutInnerStep 2 _ hin d.1.n _ t1) fun _ t2 =>
        (memoryCost_pure _ t2).le) (Nat.zero_le _)) (by omega)

/-! ### Admissibility (`ValidHistory`) -/

/-- The solver's memory invariant: well-formed memory and an allocated scratch area. -/
abbrev EkReady (w : ℕ) (c : Ctx) (t : Memory.State) : Prop :=
  Memory.WellFormed w t ∧ c.scratchBase + ekScratch c.n ≤ t.frontier

local macro "ek_ready_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [EkReady, CtxFits, ekScratch, ekBound, capAddr, flowAddr, distAddr,
    predAddr, Prod.fst, Prod.snd] at *
  omega))

private theorem validHistory_readResCap {w : ℕ} {d : (Ctx × ℕ) × ℕ} {t : Memory.State}
    (ht : EkReady w d.1.1 t) (hlay : d.1.1.matBase + d.1.1.n * d.1.1.n ≤ d.1.1.scratchBase)
    (hu : d.1.2 < d.1.1.n) (hv : d.2 < d.1.1.n) :
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (readResCap d)) := by
  rcases d with ⟨⟨c, u⟩, v⟩
  have := capAddr_lt_scratchBase hlay hu hv
  have := flowAddr_lt_distAddr hu hv
  have := flowAddr_lt_distAddr hv hu
  rw [readResCap]
  valid_prog <;> ek_ready_omega

/-- The residual search accesses valid words when the context fits and its scratch is allocated. -/
theorem validHistory_bfsProg {w : ℕ} {d : Ctx × ℕ} {t : Memory.State}
    (hc : CtxFits w d.1) (hs : d.2 < d.1.n) (ht : EkReady w d.1 t) :
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (bfsProg d)) := by
  obtain ⟨c, src⟩ := d
  obtain ⟨hlay, hws, -⟩ := hc
  rw [bfsProg, ResidualBfs.search]
  refine validHistory_bind_inv ht (validHistory_fillConstProg (base := distAddr c 0) (val := c.n)
    (count := c.n) ht.1 (by ek_ready_omega) (hws.of_le (by ek_ready_omega))) fun _ t1 ht1 => ?_
  refine validHistory_bind_inv ht1 (validHistory_write (by ek_ready_omega) (fits_zero w))
    fun _ t2 ht2 => ?_
  refine validHistory_bind_inv ht2
    (validHistory_write (by ek_ready_omega) (hws.of_le (by ek_ready_omega))) fun _ t3 ht3 => ?_
  refine validHistory_iterate_nat_bind ht3
    (fun layer hlayer t' ht' => ⟨?_, clientResult_bfsLayerStep _ _⟩)
    fun _ _ _ => validHistory_pure _ _ _
  rw [bfsLayerStep, ResidualBfs.visitLayer]
  refine validHistory_read_bind (by ek_ready_omega) ?_
  refine validHistory_iterate_nat_bind ht' (fun u hu t'' ht'' => ⟨?_, clientResult_bfsMidStep _ _⟩)
    fun _ _ _ => validHistory_pure _ _ _
  rw [bfsMidStep, ResidualBfs.visitVertex]
  refine validHistory_read_bind (by ek_ready_omega) ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_iterate_nat_bind ht''
    (fun v hv t3 ht3 => ⟨?_, clientResult_bfsInnerStep _ _⟩)
    fun _ _ _ => validHistory_pure _ _ _
  rw [bfsInnerStep, ResidualBfs.visitNeighbor]
  valid_prog [validHistory_readResCap (d := ((c, u), v)) ht3 hlay hu hv]
  all_goals first
    | ek_ready_omega
    | exact hws.of_le (by ek_ready_omega)

private theorem validHistory_bnStep {w : ℕ} {d : Ctx × (ℕ × ℕ)} {t : Memory.State}
    (hlay : d.1.matBase + d.1.n * d.1.n ≤ d.1.scratchBase) (hn : 0 < d.1.n) (ht : EkReady w d.1 t) :
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (bnStep d)) := by
  rw [bnStep]
  valid_prog [validHistory_readResCap] <;> ek_ready_omega

private theorem validHistory_augStep {w : ℕ} {d : (Ctx × ℕ) × ℕ} {t : Memory.State}
    (hc : CtxFits w d.1.1) (hn : 0 < d.1.1.n) (ht : EkReady w d.1.1 t) :
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (augStep d)) := by
  rcases d with ⟨⟨c, δ⟩, cur⟩
  obtain ⟨-, -, hwb⟩ := hc
  rw [augStep]
  valid_prog
  all_goals first
    | ek_ready_omega
    | exact (ht.1.mem_fits _).of_le (Nat.sub_le _ _)
    | exact hwb.of_le (by split_ifs <;> ek_ready_omega)
    | (have := flowAddr_lt_distAddr (c := c) (u := cur) ‹cur < c.n› ‹_ < c.n›
       have := flowAddr_lt_distAddr (c := c) (v := cur) ‹_ < c.n› ‹cur < c.n›
       ek_ready_omega)

theorem validHistory_roundStep {w : ℕ} {d : (Ctx × (ℕ × ℕ)) × ℕ} {t : Memory.State}
    (hc : let ((c, _), _) := d; CtxFits w c)
    (hs : let ((c, (s, _)), _) := d; s < c.n)
    (hsnk : let ((c, (_, t')), _) := d; t' < c.n)
    (ht : EkReady w (let ((c, _), _) := d; c) t) :
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (roundStep d)) := by
  obtain ⟨⟨c, src, snk⟩, st⟩ := d
  have hn : 0 < c.n := by omega
  rw [roundStep]
  refine validHistory_read_bind (by ek_ready_omega) ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_inv ht (validHistory_bfsProg (d := (c, src)) hc hs ht) fun _ t1 ht1 => ?_
  refine validHistory_read_bind (by ek_ready_omega) ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_inv ht1
    (validHistory_iterate_inv (EkReady w c) bnStep c
      (fun a t' ht' => validHistory_bnStep (d := (c, a)) hc.1 hn ht') _ _ ht1)
    fun r t2 ht2 => validHistory_bind_step
      (validHistory_iterate_inv (EkReady w c) augStep (c, r.2)
        (fun a t' ht' => validHistory_augStep (d := ((c, r.2), a)) hc hn ht') _ snk ht2)
      (validHistory_pure _ _ _)

theorem validHistory_cutOuterStep {w : ℕ} {d : Ctx × (ℕ × ℕ)} {t : Memory.State}
    (hlay : d.1.matBase + d.1.n * d.1.n ≤ d.1.scratchBase)
    (hu : let (c, (u, _)) := d; u < c.n)
    (ht : EkReady w d.1 t) :
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (cutOuterStep d)) := by
  rw [cutOuterStep]
  refine validHistory_read_bind (by ek_ready_omega) ?_
  refine validHistory_ite (fun _ => ?_) (fun _ => validHistory_pure _ _ _)
  refine validHistory_bind_step
    (validHistory_iterate_fst (Inv := EkReady w d.1) d.1.n 0 _
      (fun v hv b t' ht' => ⟨?_, clientResult_cutInnerStep_fst _ _ _⟩) ht) (validHistory_pure _ _ _)
  have := capAddr_lt_scratchBase hlay hu (by omega : v < d.1.n)
  rw [cutInnerStep]
  valid_prog <;> ek_ready_omega

/-! ### Frame and result bound of internal subroutines -/

theorem preservesAt_augStep {a : ℕ} {c : Ctx} {δ cur : ℕ}
    (ha : a < flowAddr c 0 0 ∨ distAddr c 0 ≤ a) : PreservesAt a (augStep ((c, δ), cur)) := by
  rw [augStep]
  refine preservesAt_bind (preservesAt_read _ _) fun _ => ?_
  split_ifs with hcur
  · refine preservesAt_bind (preservesAt_read _ _) fun p => ?_
    split_ifs with hp
    · have := flowAddr_lt_distAddr (c := c) hcur hp
      have := flowAddr_lt_distAddr (c := c) hp hcur
      refine preservesAt_bind (preservesAt_read _ _) fun _ =>
        preservesAt_bind (preservesAt_read _ _) fun _ =>
        preservesAt_ite _ ?_ (preservesAt_pure _ _)
      exact preservesAt_bind (preservesAt_write _ (by ek_omega)) fun _ =>
        preservesAt_map _ (preservesAt_write _ (by ek_omega))
    · exact preservesAt_pure _ _
  · exact preservesAt_pure _ _

theorem preservesAt_roundStep {a : ℕ} {c : Ctx} {src snk sv : ℕ}
    (hs : src < c.n)
    (ha : a < c.scratchBase ∨ c.scratchBase + ekScratch c.n ≤ a) :
    PreservesAt a (roundStep ((c, (src, snk)), sv)) := by
  rw [roundStep]
  refine preservesAt_bind (preservesAt_read _ _) fun _ =>
    preservesAt_ite _ ?_ (preservesAt_pure _ _)
  refine preservesAt_bind (preservesAt_bfsProg (d := (c, src)) hs (by ek_omega)) fun _ =>
    preservesAt_bind (preservesAt_read _ _) fun _ =>
    preservesAt_ite _ ?_ (preservesAt_pure _ _)
  refine preservesAt_bind (fun t => congrArg (fun st : Memory.State => st.mem a)
    (clientState_iterate_eq_of _ _ (fun _ => bnStep_state _) _ _ t)) fun _ =>
    preservesAt_bind (preservesAt_iterate (fun _ => preservesAt_augStep (c := c) (by ek_omega)) _ _)
      fun _ => preservesAt_pure _ _

private theorem cutInnerStep_acc_le (d : (Ctx × ℕ) × (ℕ × ℕ)) (t : Memory.State)
    (h : d.2.2 ≤ d.1.1.n * d.1.1.n * d.1.1.capBound + d.1.1.capBound) :
    ((Memory.spec 0).clientResult t (cutInnerStep d)).2 ≤
      d.1.1.n * d.1.1.n * d.1.1.capBound + d.1.1.capBound := by
  rcases d with ⟨⟨c, u⟩, ⟨v, acc⟩⟩
  simp only [cutInnerStep, client_simps, clientResult_bind_read]
  split_ifs <;> omega

theorem cutOuterStep_acc_le (d : Ctx × (ℕ × ℕ)) (t : Memory.State)
    (h : let (c, (_, acc)) := d; acc ≤ c.n * c.n * c.capBound + c.capBound) :
    ((Memory.spec 0).clientResult t (cutOuterStep d)).2 ≤
      d.1.n * d.1.n * d.1.capBound + d.1.capBound := by
  rcases d with ⟨c, ⟨u, acc⟩⟩
  simp only [cutOuterStep, client_simps, clientResult_bind_read]
  split_ifs
  · exact iterate_invariant_of cutInnerStep (c, u)
      (fun _ (va : ℕ × ℕ) _ => va.2 ≤ c.n * c.n * c.capBound + c.capBound)
      (fun _ va t' hva => cutInnerStep_acc_le ((c, u), va) t' hva) h
  · exact h

/-! ### Semantics: residual capacities and the breadth-first search -/

section Semantics

variable {n mb sb B : ℕ} {W : Fin n → Fin n → ℕ} {src snk : Fin n}

/-- The state holds the capacities `W` at `mb`. -/
@[expose] def MatLoaded (n mb : ℕ) (W : Fin n → Fin n → ℕ) (t : Memory.State) : Prop :=
  ∀ u v : Fin n, t.mem (mb + u.val * n + v.val) = W u v

/-- The state holds the flow `f` at `sb`. -/
@[expose] def FlowStored {N : Network (Fin n)} (sb : ℕ) (f : N.Flow) (t : Memory.State) : Prop :=
  ∀ x y : Fin n, t.mem (sb + x.val * n + y.val) = f x y

theorem MatLoaded.congr {t t' : Memory.State} (hlay : mb + n * n ≤ sb)
    (hW : MatLoaded n mb W t) (h : ∀ a < sb + n * n, t'.mem a = t.mem a) :
    MatLoaded n mb W t' :=
  fun u v => (h (mb + u.val * n + v.val) (by
    have := List.mul_add_lt_sq u.isLt v.isLt
    omega)).trans (hW u v)

theorem FlowStored.congr {N : Network (Fin n)} {f : N.Flow} {t t' : Memory.State}
    (hf : FlowStored sb f t) (h : ∀ a < sb + n * n, t'.mem a = t.mem a) :
    FlowStored sb f t' :=
  fun x y => (h _ (by
    have := List.mul_add_lt_sq x.isLt y.isLt
    omega)).trans (hf x y)

theorem readResCap_spec (hB : ∀ u v, W u v ≤ B) {t : Memory.State}
    (hW : MatLoaded n mb W t) {f : (Network.mk W src snk).Flow} (hf : FlowStored sb f t)
    (u v : Fin n) :
    (Memory.spec 0).clientResult t (readResCap ((⟨n, mb, sb, B⟩, u.val), v.val)) =
      f.resCap u v := by
  have hc : W u v ≤ B ∧ f u v ≤ W u v ∧ f v u ≤ B :=
    ⟨hB u v, f.le_cap u v, (f.le_cap v u).trans (hB v u)⟩
  simp only [readResCap, capAddr, flowAddr, clientResult_bind_read, hW u v, hf u v, hf v u,
    ite_eq_left hc, clientResult_pure]
  rfl

theorem bfsProg_spec (hB : ∀ u v, W u v ≤ B) (hlay : mb + n * n ≤ sb)
    {s : Memory.State} (hW : MatLoaded n mb W s)
    (f : (Network.mk W src snk).Flow) (hf : FlowStored sb f s) :
    let t := (Memory.spec 0).clientState s (bfsProg (⟨n, mb, sb, B⟩, src.val))
    (∀ a < sb + n * n, t.mem a = s.mem a) ∧
      (∀ x : Fin n, t.mem (distAddr ⟨n, mb, sb, B⟩ x.val) = f.resDist x) ∧
      (∀ x : Fin n, 0 < f.resDist x → f.resDist x < n →
        ∃ u : Fin n,
          t.mem (predAddr ⟨n, mb, sb, B⟩ x.val) = u.val ∧
          f.resDist u + 1 = f.resDist x ∧
          0 < f.resCap u x) :=
  ResidualBfs.search_spec Ctx.n (fun c => distAddr c 0) (fun c => predAddr c 0)
    readResCap (c := ⟨n, mb, sb, B⟩) (N := Network.mk W src snk) f (by rfl)
    (fun t ht u v => ⟨readResCap_spec hB (hW.congr hlay ht) (hf.congr ht) u v,
      readResCap_state _ t⟩)

end Semantics

/-! ### Shared helpers for uniform Edmonds–Karp reductions -/

section UniformHelpers

/-- Joint `(clientState, clientResult)` evaluation of a `Memory.Prog` at width `0`. -/
@[expose] def clientEval {α : Type} (s : Memory.State) (p : Memory.Prog α) :
    Memory.State × α :=
  ((Memory.spec 0).clientState s p, (Memory.spec 0).clientResult s p)

/-- Bind reduction for `clientEval`. -/
@[simp]
theorem clientEval_bind {α β : Type} (s : Memory.State) (p : Memory.Prog α)
    (k : α → Memory.Prog β) :
    clientEval s (p >>= k) =
      clientEval ((Memory.spec 0).clientState s p) (k ((Memory.spec 0).clientResult s p)) := by
  rw [clientEval, clientEval, clientState_bind, clientResult_bind]

/-- Read-bind reduction for `clientEval`. -/
theorem clientEval_bind_read {β : Type} (s : Memory.State) (a : ℕ) (k : ℕ → Memory.Prog β) :
    clientEval s (Memory.read a >>= k) = clientEval s (k (s.mem a)) := by
  rw [clientEval, clientEval, clientState_bind_read, clientResult_bind_read]

/-- Pure reduction for `clientEval`. -/
@[simp]
theorem clientEval_pure {α : Type} (s : Memory.State) (x : α) :
    clientEval s (pure x) = (s, x) := by
  rw [clientEval, clientState_pure, clientResult_pure]

/-- Convert a linear step bound in `memoryCost` and a polynomial `memoryCost ≤ K * p` bound into
`steps + 1 ≤ (c₂ * C₀ + 1) * p`. -/
theorem step_bound_of_cost_le {steps C₀ mc K c₁ c₂ p : ℕ} (hp : 1 ≤ p)
    (hbound : steps + 1 ≤ C₀ * (mc + c₁) + 1) (hmc : mc ≤ K * p) (hK : K + c₁ ≤ c₂) :
    steps + 1 ≤ (c₂ * C₀ + 1) * p := by
  have h1 : mc + c₁ ≤ c₂ * p := by nlinarith
  have h2 := Nat.mul_le_mul_left C₀ h1
  nlinarith

/-- Bound `ekCost nv` when `nv + 1 ≤ 3 * k`. -/
theorem ekCost_three_mul_le {nv k : ℕ} (hnv : nv + 1 ≤ 3 * k) :
    ekCost nv ≤ 4860 * k ^ 5 := by
  have hpow : (nv + 1) ^ 5 ≤ (3 * k) ^ 5 := Nat.pow_le_pow_left hnv 5
  have h35 : (3 * k) ^ 5 = 243 * k ^ 5 := by ring
  dsimp only [ekCost]
  omega

/-- Updating a row-major `n × n` matrix cell `(a, b)` at `base` transforms a pointwise matrix
invariant `f` into `f'`. -/
theorem rowMajor_update_eq {base n a b v : ℕ} {f f' : ℕ → ℕ → ℕ} {mem : ℕ → ℕ}
    (hb : b < n)
    (hmat : ∀ x y : Fin n, mem (base + x.val * n + y.val) = f x.val y.val)
    (hF : ∀ x y, x < n → y < n → (if x = a ∧ y = b then v else f x y) = f' x y) :
    ∀ x y : Fin n,
      Function.update mem (base + a * n + b) v (base + x.val * n + y.val) = f' x.val y.val := by
  intro x y
  have hc : base + x.val * n + y.val = base + a * n + b ↔ x.val = a ∧ y.val = b := by
    refine ⟨fun h => ?_, ?_⟩
    · rcases lt_trichotomy x.val a with hlt | rfl | hgt
      · exact absurd h (by nlinarith [y.isLt, hb])
      · exact ⟨rfl, by omega⟩
      · exact absurd h (by nlinarith [y.isLt, hb])
    · rintro ⟨rfl, rfl⟩
      rfl
  simp only [Function.update_apply, hc, hmat]
  exact hF x.val y.val x.isLt y.isLt

end UniformHelpers

end Cslib.Algorithms.WordRAM.EdmondsKarp.Internal
