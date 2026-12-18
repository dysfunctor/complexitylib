/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP.Model
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP.NodeStep
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Ring

/-!
# Bottom-up nice-tree DP pass and `runTreeCSPProg` correctness

This module proves the four structural-induction cases (`subtree_leaf`, `subtree_introduce`,
`subtree_forget`, `subtree_join`) verifying `SubtreeFullSpec` for `iterate nodeStep`, assembles the
top-level `Memory.Prog` entry point `runTreeCSPProg`, and proves its exact-basis Word-RAM
realization certificate.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.runTreeCSPProg`: top-level Word-RAM dynamic program.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.inputFits_encode`: input word-width fit lemma.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.runTreeCSPProg_spec`: end-to-end validity, output
  equality with `TreeCSPInstance.result`, and step-cost bound `inst.stepBound`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.runTreeCSPProg_realizes`: exact-basis Word-RAM
  realization certificate.
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open SimpleGraph
open Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

attribute [local wram_arith] TreeCSPInstance.wordBound

private abbrev cspFLo (inst : TreeCSPInstance) : ℕ :=
  (subtreeEnv inst).descBase + 4 * inst.tree.size

private abbrev cspPerSpace (inst : TreeCSPInstance) : ℕ :=
  maxTableExp inst.tree + 2 + inst.domainSize ^ maxTableExp inst.tree

private abbrev cspPerCost (inst : TreeCSPInstance) : ℕ :=
  16 + 4 * maxTableExp inst.tree + inst.vars.length +
    inst.domainSize ^ maxTableExp inst.tree *
      (maxTableExp inst.tree ^ 2 + maxTableExp inst.tree + 4 +
        3 * inst.constraints.length + inst.totalArity * (2 * maxTableExp inst.tree + 3))

/-- Unpack a 4-word serialized tree record and its upper frontier bound. -/
private theorem holdsIn_treeWord {addr t0 t1 t2 t3 : ℕ} {s : Memory.State}
    (h : HoldsIn addr [t0, t1, t2, t3] s) :
    s.mem addr = t0 ∧ s.mem (addr + 1) = t1 ∧ s.mem (addr + 2) = t2 ∧
    s.mem (addr + 3) = t3 ∧ addr + 3 < s.frontier := by
  have hlen := h.1
  simp only [List.length_cons, List.length_nil] at hlen
  rw [HoldsIn.cons_iff, HoldsIn.cons_iff, HoldsIn.cons_iff, HoldsIn.cons_iff] at h
  obtain ⟨_, h0, _, h1, _, h2, _, h3, _⟩ := h
  exact ⟨h0, h1, h2, h3, by omega⟩

/-- The DP entry bound for any subtree `T` fits in `w` bits. -/
private theorem fits_entryCap {w : ℕ} (inst : TreeCSPInstance) (hw : Fits w inst.wordBound)
    {T : NiceTree ℕ}
    (hafc : activeForgetCount inst.vars T ≤ activeForgetCount inst.vars inst.tree) :
    Fits w (if inst.counting then inst.domainSize ^ activeForgetCount inst.vars T else 1) := by
  have := Nat.pow_le_pow_right inst.domainSize_pos hafc
  unfold TreeCSPInstance.wordBound TreeCSPInstance.maxEntryBound at hw
  dsimp only at hw
  cases hc : inst.counting <;> simp only [hc, ↓reduceIte, Bool.false_eq_true] at hw ⊢ <;> fits

/-- A subtree's DP table size `q ^ |bagList S|` fits in `w` bits. -/
private theorem fits_bagPow {w : ℕ} (inst : TreeCSPInstance) (hw : Fits w inst.wordBound)
    {S : NiceTree ℕ} (hexp : maxTableExp S ≤ maxTableExp inst.tree) :
    Fits w (inst.domainSize ^ (bagList S).length) := by
  obtain ⟨_, _, _, _, hfit_total, _, _, _, _, hperSpace_le_total, _, _⟩ := subtree_setup inst hw
  have hpow := Nat.pow_le_pow_right inst.domainSize_pos
    ((bagList_length_le_maxTableExp S).trans hexp)
  fits

/-- Any frontier addition bounded by `cspPerSpace inst` fits under the remaining space budget. -/
private theorem fits_of_budget {w X : ℕ} (inst : TreeCSPInstance) (hw : Fits w inst.wordBound)
    {s : Memory.State}
    (hbud : s.frontier + cspPerSpace inst ≤ cspFLo inst + inst.tree.size * cspPerSpace inst)
    (hX : X ≤ cspPerSpace inst) :
    Fits w (s.frontier + X) := by
  have hfit_total : Fits w (cspFLo inst + inst.tree.size * cspPerSpace inst) :=
    (subtree_setup inst hw).2.2.2.2.1
  fits

/-- Common word-fit and descriptor-range bounds shared by every `nodeStepSafe` branch. -/
private theorem nodeStepSafe_prefix {w : ℕ} (inst : TreeCSPInstance) (hw : Fits w inst.wordBound)
    {cur : ℕ} (hcur : cur + 1 ≤ inst.tree.size) :
    let env := subtreeEnv inst
    Fits w 4 ∧ Fits w (cur + 1) ∧ Fits w (env.treePtr + 4 * cur + 3) ∧
    Fits w (env.descBase + 4 * cur + 3) ∧ env.descBase + 4 * cur + 4 ≤ cspFLo inst := by
  obtain ⟨_, hfit_4, _, hfit_tree, hfit_total, _, _, hcons_lt, _, _, _, _⟩ := subtree_setup inst hw
  exact ⟨hfit_4, hfit_tree.of_le hcur,
    hfit_total.of_le (by dsimp only [subtreeEnv, cspFLo] at hcons_lt ⊢; omega),
    hfit_total.of_le (by dsimp only [subtreeEnv, cspFLo]; omega),
    by dsimp only [subtreeEnv, cspFLo]; omega⟩

/-- Any descriptor slot `idx < inst.tree.size` fits its last address word in `w` bits. -/
private theorem fits_descSlot {w : ℕ} (inst : TreeCSPInstance) (hw : Fits w inst.wordBound)
    {idx : ℕ} (hidx : idx < inst.tree.size) :
    Fits w ((subtreeEnv inst).descBase + 4 * idx + 3) :=
  (subtree_setup inst hw).2.2.2.2.1.of_le (by dsimp only [subtreeEnv, cspFLo]; omega)

/-- Any slice of the serialized tree array survives writes confined to descriptor slots. -/
private theorem frame_treeSlice (inst : TreeCSPInstance)
    {lo hi pos : ℕ} {xs : List ℕ} {s t : Memory.State}
    (h : HoldsIn ((subtreeEnv inst).treePtr + 4 * pos) xs s)
    (hlen : 4 * pos + xs.length ≤ 4 * inst.tree.size)
    (hframe : FrameOutsideRange ((subtreeEnv inst).descBase + 4 * lo)
      ((subtreeEnv inst).descBase + 4 * hi) s t) :
    HoldsIn ((subtreeEnv inst).treePtr + 4 * pos) xs t := by
  have hlen_enc := inst.length_encode
  refine h.frame_outsideRange (.inl ?_) hframe
  dsimp only [subtreeEnv]
  omega

/-- A postorder scan advances one descriptor per node. Its allocation and cost budgets add
over adjacent ranges, and earlier memory outside their descriptor slots is preserved. -/
private structure NodeScan (w : ℕ) (env : NodeEnv) (space cost start count : ℕ)
    (s t : Memory.State) : Prop where
  safe : iterationSafe nodeStep nodeStepSafe w env count start s
  valid : (Memory.spec w).ValidHistory s
    ((Memory.spec w).clientHistory s (iterate nodeStep env count start))
  next : (Memory.spec 0).clientResult s (iterate nodeStep env count start) = start + count
  state_eq : (Memory.spec 0).clientState s (iterate nodeStep env count start) = t
  frontier : t.frontier ≤ s.frontier + count * space
  frame : FrameOutsideRange (env.descBase + 4 * start) (env.descBase + 4 * (start + count)) s t
  cost_le : memoryCost (iterate nodeStep env count start) s ≤ count * cost

private theorem NodeScan.append {w space cost start m n : ℕ} {env : NodeEnv}
    {s t u : Memory.State} (h : NodeScan w env space cost start m s t)
    (h' : NodeScan w env space cost (start + m) n t u) :
    NodeScan w env space cost start (m + n) s u := by
  refine ⟨iterationSafe_add nodeStep nodeStepSafe w env m n start s h.safe
      (by simpa only [h.next, h.state_eq] using h'.safe),
    validHistory_iterate_add nodeStep env m n start s h.valid
      (by simpa only [h.next, h.state_eq] using h'.valid), ?_, ?_, ?_, ?_, ?_⟩
  · rw [clientResult_iterate_add, h.next, h.state_eq, h'.next, Nat.add_assoc]
  · rw [clientState_iterate_add, h.next, h.state_eq, h'.state_eq]
  · rw [Nat.add_mul, ← Nat.add_assoc]
    exact h'.frontier.trans (Nat.add_le_add_right h.frontier _)
  · rw [← Nat.add_assoc start m n]
    exact (h.frame.mono_range le_rfl (by omega)).trans (h'.frame.mono_range (by omega) le_rfl)
  · rw [memoryCost_iterate_add, h.next, h.state_eq, Nat.add_mul]
    exact Nat.add_le_add h.cost_le h'.cost_le

private theorem NodeScan.to_subtree {w : ℕ} {inst : TreeCSPInstance} {S : NiceTree ℕ}
    {offset count : ℕ} {s : Memory.State} (hcount : S.size = count)
    (hscan : NodeScan w (subtreeEnv inst) (cspPerSpace inst) (cspPerCost inst) offset count s
      ((Memory.spec 0).clientState s (iterate nodeStep (subtreeEnv inst) count offset)))
    (hdesc : NodeDescAt (cspFLo inst) inst.counting inst.domainSize inst.constraints inst.vars S
      ((subtreeEnv inst).descBase + 4 * (offset + count - 1))
      ((Memory.spec 0).clientState s (iterate nodeStep (subtreeEnv inst) count offset))) :
    let env := subtreeEnv inst
    let prog := iterate nodeStep env S.size offset
    let sEnd := (Memory.spec 0).clientState s prog
    iterationSafe nodeStep nodeStepSafe w env S.size offset s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    (Memory.spec 0).clientResult s prog = offset + S.size ∧
    sEnd.frontier ≤ s.frontier + S.size * cspPerSpace inst ∧
    FrameOutsideRange (env.descBase + 4 * offset) (env.descBase + 4 * (offset + S.size)) s sEnd ∧
    NodeDescAt (cspFLo inst) inst.counting inst.domainSize inst.constraints inst.vars S
      (env.descBase + 4 * (offset + S.size - 1)) sEnd ∧
    memoryCost prog s ≤ S.size * cspPerCost inst := by
  subst hcount
  exact ⟨hscan.safe, hscan.valid, hscan.next, hscan.frontier, hscan.frame, hdesc, hscan.cost_le⟩

/-- Dispatch one post-order `iterate nodeStep env 1 cur` step through a selected node handler `P`,
packaging validity, next index, frontier/range framing, `NodeDescAt`, and `cspPerCost` into a
1-step `NodeScan`. Callers pass `rfl` for `hstep`, which determines `k`. -/
private theorem nodeStep_dispatch {w : ℕ} (inst : TreeCSPInstance) (T : NiceTree ℕ) (cur : ℕ)
    (s : Memory.State)
    (htree_lt : (subtreeEnv inst).treePtr + 4 * cur + 3 < s.frontier)
    {k : ℕ → ℕ → ℕ → ℕ → Memory.Prog ℕ}
    (hstep : nodeStep (subtreeEnv inst, cur) = do
      let tag ← Memory.read ((subtreeEnv inst).treePtr + 4 * cur)
      let arg ← Memory.read ((subtreeEnv inst).treePtr + 4 * cur + 1)
      let ch1 ← Memory.read ((subtreeEnv inst).treePtr + 4 * cur + 2)
      let ch2 ← Memory.read ((subtreeEnv inst).treePtr + 4 * cur + 3)
      k tag arg ch1 ch2)
    (P : Memory.Prog Unit)
    (hk : k (s.mem ((subtreeEnv inst).treePtr + 4 * cur))
        (s.mem ((subtreeEnv inst).treePtr + 4 * cur + 1))
        (s.mem ((subtreeEnv inst).treePtr + 4 * cur + 2))
        (s.mem ((subtreeEnv inst).treePtr + 4 * cur + 3)) =
      P >>= fun _ => pure (cur + 1))
    (hsafe : nodeStepSafe w (subtreeEnv inst, cur) s)
    (hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s P))
    (hfr : ((Memory.spec 0).clientState s P).frontier ≤ s.frontier + cspPerSpace inst)
    (hframe : FrameOutsideRange ((subtreeEnv inst).descBase + 4 * cur)
      ((subtreeEnv inst).descBase + 4 * cur + 4) s ((Memory.spec 0).clientState s P))
    (hdesc : NodeDescAt (cspFLo inst) inst.counting inst.domainSize inst.constraints inst.vars T
      ((subtreeEnv inst).descBase + 4 * cur) ((Memory.spec 0).clientState s P))
    (hc : 4 + memoryCost P s ≤ cspPerCost inst) :
    let env := subtreeEnv inst
    let sEnd := (Memory.spec 0).clientState s (iterate nodeStep env 1 cur)
    NodeScan w env (cspPerSpace inst) (cspPerCost inst) cur 1 s sEnd ∧
    NodeDescAt (cspFLo inst) inst.counting inst.domainSize inst.constraints inst.vars T
      (env.descBase + 4 * cur) sEnd := by
  let env := subtreeEnv inst
  have hft : Memory.FramedTriple w s (iterate nodeStep env 1 cur) (4 + memoryCost P s) Set.univ
      fun r t => r = cur + 1 ∧ t = (Memory.spec 0).clientState s P := by
    change Memory.FramedTriple w s (nodeStep (env, cur) >>= fun r => pure r) _ _ _
    rw [bind_pure, hstep]
    refine Memory.FramedTriple.mono (c := memoryCost P s + 1 + 1 + 1 + 1)
      ?_ (by omega) fun _ _ => id
    iterate 4 refine Memory.FramedTriple.read_bind (by omega) ?_
    rw [hk]
    exact Memory.FramedTriple.call_eq (c₂ := 0)
      (Memory.FramedTriple.univ_of_realization hv le_rfl rfl rfl) subset_rfl
      (Memory.FramedTriple.pure ⟨rfl, rfl⟩)
  obtain ⟨hv_it, hc_it, -, hres_it, hst_it⟩ := framedTriple_iff_realization.mp hft
  refine ⟨⟨⟨hsafe, trivial⟩, hv_it, hres_it, rfl,
    by rw [hst_it, Nat.one_mul]; exact hfr,
    by rw [hst_it]; simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using hframe,
    by rw [Nat.one_mul]; exact hc_it.trans hc⟩,
    by rw [hst_it]; exact hdesc⟩

/-- Runs a child subtree induction hypothesis, advancing frontier, well-formedness, budget,
and framed `vars`/`constraints` slices in one step. Shared by `subtree_unary` and
`subtree_join`. -/
private theorem runSubtree {w : ℕ} (inst : TreeCSPInstance)
    (sub : NiceTree ℕ) (offset : ℕ) (s : Memory.State) (rem : ℕ)
    (ih : ∀ offset s, SubtreeFullSpec w inst sub offset s)
    (hsz : offset + sub.size ≤ inst.tree.size)
    (hexp : maxTableExp sub ≤ maxTableExp inst.tree)
    (hmv : maxTreeVert sub ≤ maxTreeVert inst.tree)
    (hafc : activeForgetCount inst.vars sub ≤ activeForgetCount inst.vars inst.tree)
    (hwf : Memory.WellFormed w s)
    (hFlo : cspFLo inst ≤ s.frontier)
    (hbud : s.frontier + (sub.size + rem) * cspPerSpace inst ≤
      cspFLo inst + inst.tree.size * cspPerSpace inst)
    (hvars : HoldsIn (subtreeEnv inst).varsPtr inst.vars s)
    (htree : HoldsIn ((subtreeEnv inst).treePtr + 4 * offset) (encodeNiceTreeAux offset sub) s)
    (hcons : HoldsIn (subtreeEnv inst).consRawPtr
      (inst.constraints.flatMap ConstraintTable.encode) s) :
    let env := subtreeEnv inst
    ∃ s' : Memory.State,
      NodeScan w env (cspPerSpace inst) (cspPerCost inst) offset sub.size s s' ∧
      Memory.WellFormed w s' ∧
      cspFLo inst ≤ s'.frontier ∧
      s'.frontier + rem * cspPerSpace inst ≤ cspFLo inst + inst.tree.size * cspPerSpace inst ∧
      HoldsIn env.varsPtr inst.vars s' ∧
      HoldsIn env.consRawPtr (inst.constraints.flatMap ConstraintTable.encode) s' ∧
      NodeDescAt (cspFLo inst) inst.counting inst.domainSize inst.constraints inst.vars sub
        (env.descBase + 4 * (offset + sub.size - 1)) s' := by
  rw [Nat.add_mul] at hbud
  obtain ⟨hsafe, hv, hres, hfr, hframe, hdesc, hc⟩ :=
    ih offset s hsz hexp hmv hafc hwf hFlo
      (by dsimp only [cspFLo, cspPerSpace, subtreeEnv] at hbud ⊢; omega) hvars htree hcons
  have hlen := inst.length_encode
  refine ⟨_, ⟨hsafe, hv, hres, rfl, hfr, hframe, hc⟩, wellFormed_clientState hwf hv,
    hFlo.trans hframe.1, by dsimp only [cspFLo, cspPerSpace, subtreeEnv] at hbud hfr ⊢; omega,
    hvars.frame_outsideRange (.inl (by dsimp only [subtreeEnv]; omega)) hframe,
    hcons.frame_outsideRange (.inl (by dsimp only [subtreeEnv]; omega)) hframe, hdesc⟩

/-- The induction step for a node `T` with one child, serialized as
`encodeNiceTreeAux offset child ++ [tag, v, offset + child.size - 1, 0]`. Given
`SubtreeFullSpec` for `child` and a 1-step `NodeScan` + `NodeDescAt` for the root (`hroot`),
produces `SubtreeFullSpec` for `T`. `subtree_introduce` and `subtree_forget` supply `hroot`. -/
private theorem subtree_unary {w : ℕ} (inst : TreeCSPInstance)
    (T child : NiceTree ℕ) (tag v : ℕ) (hsize : T.size = child.size + 1)
    (hexpT : maxTableExp child ≤ maxTableExp T) (hmvT : maxTreeVert child ≤ maxTreeVert T)
    (hafcT : activeForgetCount inst.vars child ≤ activeForgetCount inst.vars T)
    (henc : ∀ offset, encodeNiceTreeAux offset T =
      encodeNiceTreeAux offset child ++ [tag, v, offset + child.size - 1, 0])
    (ih : ∀ offset s, SubtreeFullSpec w inst child offset s)
    (hroot :
      let env := subtreeEnv inst
      ∀ (offset : ℕ) (s₁ : Memory.State),
        let cur := offset + child.size
        offset + T.size ≤ inst.tree.size →
        maxTableExp T ≤ maxTableExp inst.tree →
        maxTreeVert T ≤ maxTreeVert inst.tree →
        activeForgetCount inst.vars T ≤ activeForgetCount inst.vars inst.tree →
        Memory.WellFormed w s₁ →
        cspFLo inst ≤ s₁.frontier →
        s₁.frontier + cspPerSpace inst ≤ cspFLo inst + inst.tree.size * cspPerSpace inst →
        HoldsIn env.varsPtr inst.vars s₁ →
        HoldsIn env.consRawPtr (inst.constraints.flatMap ConstraintTable.encode) s₁ →
        HoldsIn (env.treePtr + 4 * cur) [tag, v, cur - 1, 0] s₁ →
        NodeDescAt (cspFLo inst) inst.counting inst.domainSize inst.constraints inst.vars child
          (env.descBase + 4 * (cur - 1)) s₁ →
        let sEnd := (Memory.spec 0).clientState s₁ (iterate nodeStep env 1 cur)
        NodeScan w env (cspPerSpace inst) (cspPerCost inst) cur 1 s₁ sEnd ∧
        NodeDescAt (cspFLo inst) inst.counting inst.domainSize inst.constraints inst.vars T
          (env.descBase + 4 * cur) sEnd) :
    ∀ offset s, SubtreeFullSpec w inst T offset s := by
  intro offset s hsz hexp hmv hafc hwf hs_fr hfit_bud hvars htree hcons
  rw [henc, HoldsIn.append_iff, length_encodeNiceTreeAux] at htree
  obtain ⟨htree_ch, hroot_hold⟩ := htree
  obtain ⟨s₁, childScan, hwf₁, hFlo₁, hbud₁, hvars₁, hcons₁, hdesc_ch⟩ :=
    runSubtree inst child offset s 1 ih (by rw [hsize] at hsz; omega)
      (hexpT.trans hexp) (hmvT.trans hmv) (hafcT.trans hafc)
      hwf hs_fr (hsize ▸ hfit_bud) hvars htree_ch hcons
  let cur := offset + child.size
  have hcur : cur = offset + child.size := rfl
  have hroot₁ : HoldsIn ((subtreeEnv inst).treePtr + 4 * cur) [tag, v, cur - 1, 0] s₁ := by
    rw [show (subtreeEnv inst).treePtr + 4 * offset + 4 * child.size =
        (subtreeEnv inst).treePtr + 4 * cur by omega] at hroot_hold
    exact frame_treeSlice inst hroot_hold
      (by simp only [List.length_cons, List.length_nil]; rw [hsize] at hsz; omega) childScan.frame
  obtain ⟨rootScan, hdesc_root⟩ :=
    hroot offset s₁ hsz hexp hmv hafc hwf₁ hFlo₁ (by rwa [Nat.one_mul] at hbud₁)
      hvars₁ hcons₁ hroot₁ hdesc_ch
  have hscan := childScan.append rootScan
  have hst_eq := hscan.state_eq
  exact (hst_eq ▸ hscan).to_subtree hsize
    (by rw [show offset + (child.size + 1) - 1 = cur by omega, hst_eq]
        exact hdesc_root)

private theorem subtree_forget {w : ℕ} (inst : TreeCSPInstance) (hw : Fits w inst.wordBound)
    (v : ℕ) (child : NiceTree ℕ) (ih : ∀ offset s, SubtreeFullSpec w inst child offset s) :
    ∀ offset s, SubtreeFullSpec w inst (.forget v child) offset s := by
  refine subtree_unary inst _ child 2 v (NiceTree.size_forget v child)
    (maxTableExp_le_forget v child) (maxTreeVert_le_forget v child)
    (activeForgetCount_le_forget inst.vars v child) (fun _ => rfl) ih fun
      offset s₁ hsz hexp hmv hafc _ hFlo₁ hbud₁ hvars₁ _ hroot₁ hdesc_ch => ?_
  let env := subtreeEnv inst
  let cur := offset + child.size
  let E := maxTableExp inst.tree
  have hq : 0 < inst.domainSize := inst.domainSize_pos
  obtain ⟨hpow_ge1, _, hfit_q, _, hfit_total, _, hvars_lt, _, _, _, _, hfit_tree_vert⟩ :=
    subtree_setup inst hw
  obtain ⟨htag2, harg_v, hch1_eq, -, htree_lt⟩ := holdsIn_treeWord hroot₁
  obtain ⟨hfit_4, hfit_cur1, hfit_tr3, hfit_d3, hdCur_hi⟩ :=
    nodeStepSafe_prefix inst hw (by simp only [NiceTree.size_forget] at hsz; exact hsz)
  let LB := (bagList child).erase v
  have hexp_ch : maxTableExp child ≤ E := (maxTableExp_le_forget v child).trans hexp
  have hLB_succ_le : LB.length + 1 ≤ E := le_trans (le_max_left _ _) hexp
  have hcbag_len_le : (bagList child).length ≤ E :=
    (bagList_length_le_maxTableExp child).trans hexp_ch
  have hpow_LB1_le : inst.domainSize ^ (LB.length + 1) ≤ inst.domainSize ^ E :=
    Nat.pow_le_pow_right hq hLB_succ_le
  have hpow_LB_le : inst.domainSize ^ LB.length ≤ inst.domainSize ^ E :=
    Nat.pow_le_pow_right hq (by omega)
  have hfr_le : LB.length + inst.domainSize ^ LB.length ≤ cspPerSpace inst := by
    dsimp only [cspPerSpace, E] at hLB_succ_le hpow_LB_le ⊢
    omega
  have hs₁_peak : Fits w (s₁.frontier +
      max (bagList child).length (LB.length + inst.domainSize ^ LB.length)) :=
    fits_of_budget inst hw hbud₁
      (max_le (by dsimp only [cspPerSpace, E] at hcbag_len_le ⊢; omega) hfr_le)
  have hfit_cap := fits_entryCap inst hw hafc
  have hfit_bag_el := hfit_tree_vert child ((maxTreeVert_le_forget v child).trans hmv)
  let fgArgs : ForgetNodeArgs :=
    ⟨env.mode, env.q, v, env.varsPtr, env.varsLen, env.descBase + 4 * (cur - 1),
      env.descBase + 4 * cur⟩
  obtain ⟨hv_fg, hfr_fg, hframe_fg, hdesc_fg, hc_fg⟩ :=
    forgetNodeProg_spec (w := w) inst.counting fgArgs hq rfl hvars₁ rfl
      hfit_bag_el hdesc_ch hdCur_hi hFlo₁ hs₁_peak hfit_cap
  have hsafe_root : nodeStepSafe w (env, cur) s₁ :=
    ⟨hfit_4, hfit_cur1, hfit_tr3, hfit_d3,
      Or.inr (Or.inr (Or.inl ⟨htag2, hq, hfit_q,
        hfit_total.of_le (by dsimp only [env, subtreeEnv] at hvars_lt ⊢; omega),
        hch1_eq.symm ▸ fits_descSlot inst hw
          (by simp only [NiceTree.size_forget] at hsz; omega),
        cspFLo inst, inst.counting, child, inst.constraints, inst.vars,
        rfl, hvars₁, rfl, hfit_bag_el, hch1_eq.symm ▸ hdesc_ch, hFlo₁,
        fits_bagPow inst hw hexp_ch, harg_v.symm ▸ hs₁_peak, harg_v.symm ▸ hfit_cap⟩))⟩
  have htag2' : s₁.mem ((subtreeEnv inst).treePtr + 4 * cur) = 2 := htag2
  refine nodeStep_dispatch inst (.forget v child) cur s₁ htree_lt rfl (forgetNodeProg fgArgs)
    (by
      rw [htag2', harg_v, hch1_eq]
      rfl)
    hsafe_root hv_fg (hfr_fg.trans (Nat.add_le_add_left hfr_le _)) hframe_fg hdesc_fg ?_
  have hfg_mul :
      inst.domainSize ^ LB.length *
          (inst.domainSize * ((bagList child).length * (LB.length + 1) + 1) + 1) ≤
        inst.domainSize ^ E * (E ^ 2 + 2) := by
    calc _ = inst.domainSize ^ (LB.length + 1) * ((bagList child).length * (LB.length + 1) + 1) +
            inst.domainSize ^ LB.length := by rw [Nat.pow_succ]; ring
      _ ≤ inst.domainSize ^ E * (E * E + 1) + inst.domainSize ^ E := by gcongr
      _ = inst.domainSize ^ E * (E ^ 2 + 2) := by ring
  have hmul_c : inst.domainSize ^ E * (E ^ 2 + 2) + 2 * inst.domainSize ^ E ≤
      inst.domainSize ^ E * (E ^ 2 + E + 4 + 3 * inst.constraints.length +
        inst.totalArity * (2 * E + 3)) := by
    calc _ = inst.domainSize ^ E * (E ^ 2 + 4) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  dsimp only [fgArgs, env, subtreeEnv, LB, cspPerCost, E]
    at hc_fg hfg_mul hmul_c hpow_ge1 hcbag_len_le hLB_succ_le ⊢
  omega

private theorem subtree_join {w : ℕ} (inst : TreeCSPInstance) (hw : Fits w inst.wordBound)
    (left right : NiceTree ℕ)
    (ihl : ∀ offset s, SubtreeFullSpec w inst left offset s)
    (ihr : ∀ offset s, SubtreeFullSpec w inst right offset s) :
    ∀ offset s, SubtreeFullSpec w inst (.join left right) offset s := by
  let env := subtreeEnv inst
  let E := maxTableExp inst.tree
  obtain ⟨_, _, hfit_q, _, _, _, _, _, _, _, hc_ge, _⟩ := subtree_setup inst hw
  intro offset s hsz hexp hmv hafc hwf hs_fr hfit_bud hvars htree hcons
  have hsz_l_pos := NiceTree.size_pos left
  have hsz_r_pos := NiceTree.size_pos right
  have hsz_join : offset + (left.size + right.size + 1) ≤ inst.tree.size :=
    NiceTree.size_join left right ▸ hsz
  rw [encodeNiceTreeAux, List.append_assoc, HoldsIn.append_iff, length_encodeNiceTreeAux,
    HoldsIn.append_iff, length_encodeNiceTreeAux] at htree
  obtain ⟨htree_l, htree_r0, hroot_hold⟩ := htree
  let mid := offset + left.size
  let cur := mid + right.size
  have hexp_l : maxTableExp left ≤ E := (maxTableExp_le_join_left left right).trans hexp
  have hexp_r : maxTableExp right ≤ E := (maxTableExp_le_join_right left right).trans hexp
  obtain ⟨s₁, leftScan, hwf₁, hFlo₁, hbud₁, hvars₁, hcons₁, hdesc_l⟩ :=
    runSubtree inst left offset s (right.size + 1) ihl (by omega) hexp_l
      ((maxTreeVert_le_join_left left right).trans hmv)
      ((activeForgetCount_le_join_left inst.vars left right).trans hafc)
      hwf hs_fr (by rwa [← Nat.add_assoc, ← NiceTree.size_join]) hvars htree_l hcons
  have htree_r₁ : HoldsIn (env.treePtr + 4 * mid) (encodeNiceTreeAux mid right) s₁ := by
    rw [show env.treePtr + 4 * offset + 4 * left.size = env.treePtr + 4 * mid by omega] at htree_r0
    exact frame_treeSlice inst htree_r0 (by simp only [length_encodeNiceTreeAux]; omega)
      leftScan.frame
  obtain ⟨s₂, rightScan, -, hFlo₂, hbud₂, -, -, hdesc_r⟩ :=
    runSubtree inst right mid s₁ 1 ihr (by omega) hexp_r
      ((maxTreeVert_le_join_right left right).trans hmv)
      ((activeForgetCount_le_join_right inst.vars left right).trans hafc)
      hwf₁ hFlo₁ hbud₁ hvars₁ htree_r₁ hcons₁
  have children := leftScan.append rightScan
  have hroot₂ : HoldsIn (env.treePtr + 4 * cur) [3, 0, mid - 1, cur - 1] s₂ := by
    rw [show env.treePtr + 4 * offset + 4 * left.size + 4 * right.size =
      env.treePtr + 4 * cur by omega] at hroot_hold
    exact frame_treeSlice inst hroot_hold (by simp; omega) children.frame
  have hdesc_l₂ : NodeDescAt (cspFLo inst) inst.counting inst.domainSize inst.constraints inst.vars
      left (env.descBase + 4 * (mid - 1)) s₂ :=
    hdesc_l.frame (.inl (by omega))
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (by omega)) _) rightScan.frame
  obtain ⟨htag3, -, hch1_eq, hch2_eq, htree_lt⟩ := holdsIn_treeWord hroot₂
  obtain ⟨hfit_4, hfit_cur1, hfit_tr3, hfit_d3, hdCur_hi⟩ :=
    nodeStepSafe_prefix inst hw (cur := cur) (by omega)
  have hllen_le : (bagList left).length ≤ E := (bagList_length_le_maxTableExp left).trans hexp_l
  have hrlen_le : (bagList right).length ≤ E := (bagList_length_le_maxTableExp right).trans hexp_r
  have hpow_l_le : inst.domainSize ^ (bagList left).length ≤ inst.domainSize ^ E :=
    Nat.pow_le_pow_right inst.domainSize_pos hllen_le
  have hrootSpace : inst.domainSize ^ (bagList left).length ≤ cspPerSpace inst :=
    hpow_l_le.trans (Nat.le_add_left _ _)
  have hs₂_peak : Fits w (s₂.frontier + inst.domainSize ^ (bagList left).length) :=
    fits_of_budget inst hw (by rwa [Nat.one_mul] at hbud₂) hrootSpace
  have hfit_cap := fits_entryCap inst hw hafc
  let jnArgs : JoinNodeArgs :=
    ⟨env.q, env.descBase + 4 * (mid - 1), env.descBase + 4 * (cur - 1), env.descBase + 4 * cur⟩
  obtain ⟨hv_jn, hfr_jn, hframe_jn, hdesc_jn, hc_jn⟩ :=
    joinNodeProg_spec (w := w) inst.counting jnArgs inst.domainSize_pos hdesc_l₂ hdesc_r hdCur_hi
      hFlo₂ hs₂_peak hfit_cap
  have hsafe_root : nodeStepSafe w (env, cur) s₂ :=
    ⟨hfit_4, hfit_cur1, hfit_tr3, hfit_d3,
      Or.inr (Or.inr (Or.inr ⟨by dsimp only [env] at htag3 ⊢; omega,
        by dsimp only [env] at htag3 ⊢; omega, by dsimp only [env] at htag3 ⊢; omega,
        inst.domainSize_pos, hfit_q,
        hch1_eq.symm ▸ fits_descSlot inst hw (by omega),
        hch2_eq.symm ▸ (fits_descSlot inst hw (idx := cur - 1) (by omega)).of_le (Nat.le_succ _),
        cspFLo inst, inst.counting, left, right, inst.constraints, inst.vars,
        hch1_eq.symm ▸ hdesc_l₂, hch2_eq.symm ▸ hdesc_r,
        fits_bagPow inst hw hexp_r, hs₂_peak, hfit_cap⟩))⟩
  obtain ⟨rootScan, hdesc_root⟩ :=
    nodeStep_dispatch inst (.join left right) cur s₂ htree_lt rfl (joinNodeProg jnArgs)
      (by
        rw [htag3, hch1_eq, hch2_eq]
        rfl)
      hsafe_root hv_jn (hfr_jn.trans (Nat.add_le_add_left hrootSpace _)) hframe_jn hdesc_jn (by
        have hjn_mul :
            inst.domainSize ^ (bagList left).length *
                ((bagList right).length * ((bagList left).length + 1) + 3) ≤
              inst.domainSize ^ E * (E ^ 2 + E + 4) := by
          refine Nat.mul_le_mul hpow_l_le ?_
          have hmul_lr : (bagList right).length * ((bagList left).length + 1) ≤ E * (E + 1) := by
            gcongr
          have : E * (E + 1) = E ^ 2 + E := by ring
          omega
        have hmul_c := hc_ge (E ^ 2 + E + 4) (by dsimp only [E]; omega)
        dsimp only [jnArgs, env, subtreeEnv, cspPerCost, E] at hc_jn hjn_mul hmul_c ⊢
        omega)
  have hcur_assoc : offset + (left.size + right.size) = cur := (Nat.add_assoc ..).symm
  have hscan := children.append (hcur_assoc.symm ▸ rootScan)
  have hst_eq := hscan.state_eq
  exact (hst_eq ▸ hscan).to_subtree (NiceTree.size_join left right)
    (by
      rw [show offset + (left.size + right.size + 1) - 1 = cur by omega, hst_eq, hcur_assoc]
      exact hdesc_root)

private theorem subtree_leaf {w : ℕ} (inst : TreeCSPInstance) (hw : Fits w inst.wordBound) :
    ∀ offset s, SubtreeFullSpec w inst .leaf offset s := by
  let env := subtreeEnv inst
  obtain ⟨hpow_ge1, _, _, _, _, hcons_eq, _, _, _, _, hc_ge, _⟩ := subtree_setup inst hw
  intro offset s hsz _ _ _ _ hs_fr hfit_bud _ htree hcons
  obtain ⟨htag0, -, -, -, htree_lt⟩ := holdsIn_treeWord htree
  obtain ⟨hfit_4, hfit_cur1, hfit_tr3, hfit_d3, hdCur_hi⟩ :=
    nodeStepSafe_prefix inst hw (by simpa only [NiceTree.size_leaf] using hsz)
  have hs_fr1 : Fits w (s.frontier + 1) :=
    fits_of_budget inst hw (by simpa only [NiceTree.size_leaf, Nat.one_mul] using hfit_bud)
      (by dsimp only [cspPerSpace]; omega)
  let leafArgs : LeafNodeArgs := ⟨env.consRawPtr, env.numCons, env.descBase + 4 * offset⟩
  obtain ⟨hv_lf, hfr_lf, hframe_lf, hdesc_lf, hc_lf⟩ :=
    leafNodeProg_spec (w := w) inst.counting inst.domainSize_pos leafArgs (vars := inst.vars)
      hcons rfl hdCur_hi hs_fr hs_fr1
  have hsafe0 : nodeStepSafe w (env, offset) s :=
    ⟨hfit_4, hfit_cur1, hfit_tr3, hfit_d3,
      Or.inl ⟨htag0, inst.domainSize, inst.constraints, inst.domainSize_pos, rfl, hcons,
        by rw [hcons_eq]; dsimp only [env, subtreeEnv]; wram_omega⟩⟩
  obtain ⟨rootScan, hdesc_root⟩ :=
    nodeStep_dispatch inst .leaf offset s htree_lt rfl (leafNodeProg leafArgs)
      (by dsimp only [leafArgs]; rw [ite_eq_left htag0])
      hsafe0 hv_lf (hfr_lf.trans (by dsimp only [cspPerSpace]; omega)) hframe_lf hdesc_lf (by
        have hmul_nc := (Nat.le_mul_of_pos_left (3 * inst.constraints.length) hpow_ge1).trans
          (hc_ge (3 * inst.constraints.length) (by omega))
        dsimp only [leafArgs, env, subtreeEnv, cspPerCost] at hc_lf hmul_nc ⊢
        omega)
  exact rootScan.to_subtree NiceTree.size_leaf (by rwa [Nat.add_sub_cancel])

private theorem subtree_introduce {w : ℕ} (inst : TreeCSPInstance) (hw : Fits w inst.wordBound)
    (v : ℕ) (child : NiceTree ℕ) (ih : ∀ offset s, SubtreeFullSpec w inst child offset s) :
    ∀ offset s, SubtreeFullSpec w inst (.introduce v child) offset s := by
  refine subtree_unary inst _ child 1 v (NiceTree.size_introduce v child)
    (maxTableExp_le_introduce v child) (maxTreeVert_le_introduce v child)
    (activeForgetCount_le_introduce inst.vars v child) (fun _ => rfl) ih ?_
  intro env offset s₁ cur hsz hexp hmv _ hwf₁ hFlo₁ hbud₁ _ hcons₁ hroot₁ hdesc_ch
  have hq : 0 < inst.domainSize := inst.domainSize_pos
  let E := maxTableExp inst.tree
  obtain ⟨_, _, hfit_q, _, _, _, _, hcons_lt, _, _, _, _⟩ := subtree_setup inst hw
  obtain ⟨htag1, harg_v, hch1_eq, -, htree_lt⟩ := holdsIn_treeWord hroot₁
  obtain ⟨hfit_4, hfit_cur1, hfit_tr3, hfit_d3, hdCur_hi⟩ :=
    nodeStepSafe_prefix inst hw (by simp only [NiceTree.size_introduce] at hsz; exact hsz)
  have hbag_len_le : (v :: bagList child).length ≤ E := le_trans (le_max_left _ _) hexp
  have hpow_le : inst.domainSize ^ (v :: bagList child).length ≤ inst.domainSize ^ E :=
    Nat.pow_le_pow_right hq hbag_len_le
  have hfr_le : (v :: bagList child).length +
      inst.domainSize ^ (v :: bagList child).length ≤ cspPerSpace inst := by
    dsimp only [cspPerSpace, E] at hbag_len_le hpow_le ⊢
    omega
  have hs₁_peak : Fits w (s₁.frontier +
      ((v :: bagList child).length + inst.domainSize ^ (v :: bagList child).length)) :=
    fits_of_budget inst hw hbud₁ hfr_le
  have hfit_v : Fits w v := by
    have := (le_max_left v (maxTreeVert child)).trans (hmv.trans inst.maxTreeVert_le_maxVarLabel)
    wram_omega
  have hcons_le : env.consRawPtr +
      (inst.constraints.flatMap ConstraintTable.encode).length ≤ cspFLo inst :=
    hcons_lt.trans (Nat.le_add_right _ _)
  let introArgs : IntroNodeArgs :=
    ⟨env.q, v, env.consRawPtr, env.numCons, env.descBase + 4 * (cur - 1), env.descBase + 4 * cur⟩
  obtain ⟨hv_in, hfr_in, hframe_in, hdesc_in, hc_in⟩ :=
    introNodeProg_spec (w := w) inst.counting introArgs hq hwf₁ hfit_v
      hcons₁ rfl hcons_le hdesc_ch hdCur_hi hFlo₁ hs₁_peak
  have hsafe_root : nodeStepSafe w (env, cur) s₁ :=
    ⟨hfit_4, hfit_cur1, hfit_tr3, hfit_d3,
      Or.inr (Or.inl ⟨htag1, hq, hfit_q, harg_v.symm ▸ hfit_v,
        hch1_eq.symm ▸ fits_descSlot inst hw
          (by simp only [NiceTree.size_introduce] at hsz; dsimp only [cur]; omega),
        cspFLo inst, inst.counting, child, inst.constraints, inst.vars,
        hwf₁, rfl, hcons₁, hcons_le, hch1_eq.symm ▸ hdesc_ch, hFlo₁, harg_v.symm ▸ hs₁_peak⟩)⟩
  have htag1' : s₁.mem ((subtreeEnv inst).treePtr + 4 * cur) = 1 := htag1
  refine nodeStep_dispatch inst (.introduce v child) cur s₁ htree_lt rfl (introNodeProg introArgs)
    (by
      rw [htag1', harg_v, hch1_eq]
      rfl)
    hsafe_root hv_in (hfr_in.trans (Nat.add_le_add_left hfr_le _)) hframe_in hdesc_in ?_
  have hmul_c :
      inst.domainSize ^ (v :: bagList child).length *
        (2 + 3 * inst.constraints.length +
          inst.totalArity * (2 * (v :: bagList child).length + 3)) ≤
        inst.domainSize ^ E *
          (E ^ 2 + E + 4 + 3 * inst.constraints.length + inst.totalArity * (2 * E + 3)) := by
    refine Nat.mul_le_mul hpow_le ?_
    have : inst.totalArity * (2 * (v :: bagList child).length + 3) ≤
        inst.totalArity * (2 * E + 3) := by gcongr
    omega
  dsimp only [introArgs, TreeCSPInstance.totalArity, env, subtreeEnv, cspPerCost, E]
    at hc_in hmul_c hbag_len_le ⊢
  simp only [List.length_cons] at hbag_len_le
  omega

private theorem subtree_full {w : ℕ} (inst : TreeCSPInstance) (hw : Fits w inst.wordBound) :
    ∀ (S : NiceTree ℕ) (offset : ℕ) (s : Memory.State),
      SubtreeFullSpec w inst S offset s := by
  intro S
  induction S with
  | leaf => exact subtree_leaf inst hw
  | introduce v child ih => exact subtree_introduce inst hw v child ih
  | forget v child ih => exact subtree_forget inst hw v child ih
  | join left right ihl ihr => exact subtree_join inst hw left right ihl ihr

/-- Top-level exact-basis Word-RAM program solving serialized `TreeCSPInstance` inputs. -/
def runTreeCSPProg (_ : Unit) : Memory.Prog ℕ := do
  let mode ← Memory.read 1
  let q ← Memory.read 2
  let varsLen ← Memory.read 3
  let numCons ← Memory.read 4
  let treeSize ← Memory.read 5
  let varsPtr := 6
  let treePtr := 6 + varsLen
  let consRawPtr := treePtr + 4 * treeSize
  let descBase ← Memory.allocDirty (4 * treeSize)
  let env : NodeEnv := ⟨mode, q, varsPtr, varsLen, treePtr, consRawPtr, numCons, descBase⟩
  let _ ← iterNodesProg ((env, 0), treeSize)
  let rootDesc := descBase + 4 * (treeSize - 1)
  let rootTblPtr ← Memory.read (rootDesc + 2)
  Memory.read rootTblPtr

/-- Every word of `inst.encode` (and its length) fits within `w` bits when
`Fits w inst.wordBound`. -/
theorem inputFits_encode {w : ℕ} (inst : TreeCSPInstance) (hw : Fits w inst.wordBound) :
    InputFits w inst.encode := by
  have hlen := inst.length_encode
  refine ⟨by wram_omega, fun x hx => hw.of_le ?_⟩
  simp only [TreeCSPInstance.encode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap] at hx
  unfold TreeCSPInstance.wordBound
  dsimp only
  rcases hx with ((((rfl | rfl | rfl | rfl | rfl) | hx_v) | hx_t) | ⟨ct, hct, hx_c⟩)
  · split_ifs <;> omega
  · have := Nat.le_mul_of_pos_right inst.domainSize
      (Nat.one_le_pow (maxTableExp inst.tree) inst.domainSize inst.domainSize_pos)
    omega
  · omega
  · have hcl : inst.constraints.length ≤
        (inst.constraints.flatMap ConstraintTable.encode).length := by
      rw [List.length_flatMap]
      calc inst.constraints.length
          = (inst.constraints.map fun _ => 1).sum := by simp
        _ ≤ (inst.constraints.map fun ct => (ConstraintTable.encode ct).length).sum :=
            List.sum_le_sum fun ct _ => by simp only [ConstraintTable.length_encode]; omega
    omega
  · omega
  · have : x ≤ inst.maxVarLabel := (List.mem_le_foldl_max hx_v).trans (le_max_left _ _)
    omega
  · have := encodeNiceTreeAux_max_le 0 inst.tree x hx_t
    have := inst.maxTreeVert_le_maxVarLabel
    omega
  · have hct_len : 2 + ct.scope.length + ct.table.length ≤
        (inst.constraints.flatMap ConstraintTable.encode).length :=
      ct.length_encode ▸ List.length_flatMap ▸ List.le_sum_of_mem (List.mem_map_of_mem hct)
    simp only [ConstraintTable.encode, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx_c
    rcases hx_c with ((rfl | rfl) | hx_s) | hx_t
    · omega
    · omega
    · have : x ≤ inst.maxVarLabel :=
        (List.mem_le_foldl_max (List.mem_flatMap.2 ⟨ct, hct, hx_s⟩)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      omega
    · have := ct.table_bool x hx_t
      omega

/-- Shared post-allocation pass setup used by both `runTreeCSPProg_spec` and
`runTreeCSPProg_realizes`. -/
private theorem runTreeCSP_pass {w : ℕ} (inst : TreeCSPInstance) (hw : Fits w inst.wordBound) :
    let env := subtreeEnv inst
    let s₀ := Memory.State.init inst.encode
    let s₁ : Memory.State := ⟨s₀.mem, s₀.frontier + 4 * inst.tree.size⟩
    let prog := iterate nodeStep env inst.tree.size 0
    let s₂ := (Memory.spec 0).clientState s₁ prog
    iterationSafe nodeStep nodeStepSafe w env inst.tree.size 0 s₁ ∧
    (Memory.spec w).ValidHistory s₁ ((Memory.spec w).clientHistory s₁ prog) ∧
    NodeDescAt (cspFLo inst) inst.counting inst.domainSize inst.constraints inst.vars inst.tree
      (env.descBase + 4 * (inst.tree.size - 1)) s₂ ∧
    memoryCost prog s₁ ≤ inst.tree.size * cspPerCost inst := by
  obtain ⟨hfr₀, hlen_enc, _, _, _, _, _, hvars₀, htree₀, hcons₀⟩ := holdsIn_encode_decode inst
  let s₀ := Memory.State.init inst.encode
  let s₁ : Memory.State := ⟨s₀.mem, s₀.frontier + 4 * inst.tree.size⟩
  have hfit_a1 : Fits w (s₀.frontier + 4 * inst.tree.size) := by wram_omega
  have hwf₀ : Memory.WellFormed w s₀ :=
    Memory.wellFormed_init (inputFits_encode inst hw) (hfit_a1.of_le (Nat.le_add_right _ _))
  have hwf₁ : Memory.WellFormed w s₁ :=
    wellFormed_clientState hwf₀ (validHistory_allocDirty hfit_a1)
  have hp₁ : PreservesBelow (inst.encode.length + 1) s₀ s₁ :=
    hfr₀ ▸ preservesBelow_allocDirty s₀ (4 * inst.tree.size)
  obtain ⟨hsafe, hv, _, _, _, hdesc, hc⟩ :=
    subtree_full inst hw inst.tree 0 s₁ (Nat.zero_add _).le le_rfl le_rfl le_rfl
      hwf₁ (by dsimp only [s₁, cspFLo, subtreeEnv]; rw [hfr₀])
      (by dsimp only [s₁, cspFLo, subtreeEnv]; rw [hfr₀])
      (hvars₀.mono (by omega) hp₁)
      (by
        rw [Nat.mul_zero, Nat.add_zero]
        exact htree₀.mono (by simp only [length_encodeNiceTree]; omega) hp₁)
      (hcons₀.mono (by omega) hp₁)
  exact ⟨hsafe, hv, by simpa only [Nat.zero_add] using hdesc, hc⟩

/-- Full correctness, history validity, and step-cost bound for `runTreeCSPProg`. -/
theorem runTreeCSPProg_spec {w : ℕ} (inst : TreeCSPInstance)
    (hw : Fits w inst.wordBound) :
    let s₀ := Memory.State.init inst.encode
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ (runTreeCSPProg ())) ∧
    (Memory.spec 0).clientResult s₀ (runTreeCSPProg ()) = inst.result ∧
    memoryCost (runTreeCSPProg ()) s₀ ≤ inst.stepBound := by
  dsimp only
  let s₀ := Memory.State.init inst.encode
  obtain ⟨hfr₀, _, hm1, hm2, hm3, hm4, hm5, -, -, -⟩ := holdsIn_encode_decode inst
  have hfit_a1 : Fits w (s₀.frontier + 4 * inst.tree.size) := by wram_omega
  obtain ⟨-, hv_tr, hdesc_tr, hc_tr⟩ := runTreeCSP_pass inst hw
  let env := subtreeEnv inst
  let s₁ : Memory.State := ⟨s₀.mem, s₀.frontier + 4 * inst.tree.size⟩
  let s₂ := (Memory.spec 0).clientState s₁ (iterate nodeStep env inst.tree.size 0)
  have h0_lt : 0 < (dpInstTree inst.counting inst.domainSize inst.constraints inst.vars
      inst.tree).length := by
    rw [length_dpInstTree]
    exact Nat.one_le_pow _ _ inst.domainSize_pos
  have hroot_get : s₂.mem (s₂.mem (env.descBase + 4 * (inst.tree.size - 1) + 2)) = inst.result := by
    have hg := hdesc_tr.tbl_holds.getD 0 h0_lt 0
    rw [Nat.add_zero] at hg
    exact hg
  have htr : Memory.FramedTriple w s₁ (iterNodesProg ((env, 0), inst.tree.size))
      (inst.tree.size * cspPerCost inst) Set.univ fun r t =>
        r = (Memory.spec 0).clientResult s₁ (iterate nodeStep env inst.tree.size 0) ∧ t = s₂ :=
    Memory.FramedTriple.univ_of_realization hv_tr hc_tr rfl rfl
  have hroot_desc_lt : env.descBase + 4 * (inst.tree.size - 1) + 2 < s₂.frontier :=
    Nat.lt_of_lt_of_le (by dsimp only [env]; omega) (hdesc_tr.desc_hi.trans hdesc_tr.frontier_ge)
  have hroot_tbl_lt : s₂.mem (env.descBase + 4 * (inst.tree.size - 1) + 2) < s₂.frontier :=
    Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h0_lt) hdesc_tr.tbl_holds.1
  have hft : Memory.FramedTriple w (Memory.State.init inst.encode) (runTreeCSPProg ())
      inst.stepBound Set.univ fun r _ => r = inst.result := by
    refine Memory.FramedTriple.mono
      (c := 1 + (1 + (1 + (1 + (1 + (1 + (inst.tree.size * cspPerCost inst + (1 + 1))))))))
      ?_ (by unfold TreeCSPInstance.stepBound cspPerCost; dsimp only; omega) fun _ _ => id
    unfold runTreeCSPProg
    framed_triple [hm1, hm2, hm3, hm4, hm5, hfr₀, hfit_a1]
  have hreal := framedTriple_iff_realization.mp hft
  exact ⟨hreal.1, hreal.2.2.2, hreal.2.1⟩

/-- Exact-basis Word-RAM realization certificate for `runTreeCSPProg`. -/
theorem runTreeCSPProg_realizes :
    Realizes .exact runTreeCSPProg WordEncoding.encode WordEncoding.encode
      (fun w _ s =>
        ∃ inst : TreeCSPInstance,
          s = Memory.State.init inst.encode ∧
          Fits w inst.wordBound)
      (fun _ _ => 0) := by
  unfold runTreeCSPProg
  realize [iterNodesProg_realizes]
  all_goals obtain ⟨inst, rfl, hw⟩ := h
  all_goals try exact NiceTree.size_pos inst.tree
  all_goals obtain ⟨hfr₀, hlen_enc, hm1, hm2, hm3, hm4, hm5, -, -, -⟩ := holdsIn_encode_decode inst
  all_goals try exact hw.of_le (by unfold TreeCSPInstance.wordBound; dsimp only; omega)
  rw [hm1, hm2, hm3, hm4, hm5]
  exact (runTreeCSP_pass inst hw).1

end Cslib.Algorithms.WordRAM.TreeDecomposition
