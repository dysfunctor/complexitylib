/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching
import Mathlib.Tactic.FinCases

set_option linter.privateModule false

/-!
# Concrete witnesses for `DecrementalSSSPAndMatching`

Verifies both headline dynamic-graph WordRAM implementations from
`CslibFrontier.DataStructure.DynamicGraph.WordRAM.DecrementalSSSPAndMatching`:
1. Even-Shiloach decremental bounded-distance weighted SSSP (`evenShiloachImpl`), and
2. Neiman-Solomon fully dynamic `(3/2)`-approximate matching (`neimanSolomonImpl`).
-/

namespace Cslib.DataStructure.DynamicGraph.Tests

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.WordRAM Cslib.DataStructure.DynamicGraph

private theorem prepareRep {B : Basis} {r k w base : ℕ} {P : SubroutineCode B r k}
    {D : StateTransitionSpec} {params : Fin k → ℕ} {s₀ s : D.State}
    (C : WordRAM.StateTransitionImpl P D w base params s₀) {x : Data r} (o : D.Op)
    (hr : C.rep s x) (hv : D.valid s o) :
    C.rep s ⟨C.prepareRegs o x.regs, x.mem⟩ :=
  C.rep_supported (x := x) (x' := ⟨C.prepareRegs o x.regs, x.mem⟩)
    (fun i hi => by simp [SubroutineBase.prepareRegs, hi]) (fun _ _ => rfl)
    ⟨fun i => by
      simp only [SubroutineBase.prepareRegs]
      split_ifs with hi
      · exact C.arguments_fit o hv i hi
      · exact (C.bounded hr).1 i, (C.bounded hr).2⟩ hr

/-! ### Part 1: Even-Shiloach Concrete 5-Vertex Weighted Graph & Certificate Witnesses -/
private def esEdges0 : Fin 6 → Option (WeightedArc 5)
  | 0 => some ⟨0, 1, 1⟩ | 1 => some ⟨1, 2, 2⟩ | 2 => some ⟨0, 3, 4⟩
  | 3 => some ⟨3, 2, 1⟩ | 4 => some ⟨2, 4, 1⟩ | 5 => none
private def esInitState : DecrementalSSSPState 5 6 :=
  { source := 0, capD := 6, locked := true, edges := esEdges0 }
private def esAfterDelete : DecrementalSSSPState 5 6 :=
  { source := 0, capD := 6, locked := true, edges := Function.update esEdges0 1 none }
private def esAfterIncWeight : DecrementalSSSPState 5 6 :=
  { source := 0, capD := 6, locked := true
    edges := Function.update (Function.update esEdges0 1 none) 2 (some ⟨0, 3, 5⟩) }
private abbrev esSampleImpl :=
  evenShiloachImpl (n := 5) (mCap := 6) (capD := 6) (WMax := 5) (w := 16) (base := 0) (0 : Fin 5)
    (by decide) (by decide)
example :
    ([0, 1, 2, 3, 4].map (exactTruncatedDist esInitState) = [0, 1, 3, 4, 4]) ∧
    ([0, 1, 2, 3, 4].map (exactTruncatedDist esAfterDelete) = [0, 1, 5, 4, 6]) ∧
    ([0, 1, 2, 3, 4].map (exactTruncatedDist esAfterIncWeight) = [0, 1, 6, 5, 7]) := by
  have h0 : ∀ v : Fin 5, (![0, 1, 3, 4, 4] : Fin 5 → ℕ) v = exactTruncatedDist esInitState v :=
    exactTruncatedDist_eq_of_bellman
      (by
        intro e a h
        fin_cases e <;> (dsimp [esInitState, esEdges0] at h; cases h) <;> decide)
      rfl
      (fun v => by fin_cases v <;> decide)
      (by
        intro e a h
        fin_cases e <;> (dsimp [esInitState, esEdges0] at h; cases h) <;> decide)
      (fun v hv _ => by
        fin_cases v
        · exact absurd rfl hv
        · exact ⟨0, ⟨0, 1, 1⟩, rfl, rfl, rfl⟩
        · exact ⟨1, ⟨1, 2, 2⟩, rfl, rfl, rfl⟩
        · exact ⟨2, ⟨0, 3, 4⟩, rfl, rfl, rfl⟩
        · exact ⟨4, ⟨2, 4, 1⟩, rfl, rfl, rfl⟩)
  have h1 : ∀ v : Fin 5, (![0, 1, 5, 4, 6] : Fin 5 → ℕ) v = exactTruncatedDist esAfterDelete v :=
    exactTruncatedDist_eq_of_bellman
      (by
        intro e a h
        fin_cases e <;> (dsimp [esAfterDelete, esEdges0] at h; cases h) <;> decide)
      rfl
      (fun v => by fin_cases v <;> decide)
      (by
        intro e a h
        fin_cases e <;> (dsimp [esAfterDelete, esEdges0] at h; cases h) <;> decide)
      (fun v hv _ => by
        fin_cases v
        · exact absurd rfl hv
        · exact ⟨0, ⟨0, 1, 1⟩, rfl, rfl, rfl⟩
        · exact ⟨3, ⟨3, 2, 1⟩, rfl, rfl, rfl⟩
        · exact ⟨2, ⟨0, 3, 4⟩, rfl, rfl, rfl⟩
        · exact ⟨4, ⟨2, 4, 1⟩, rfl, rfl, rfl⟩)
  have h2 : ∀ v : Fin 5, (![0, 1, 6, 5, 7] : Fin 5 → ℕ) v = exactTruncatedDist esAfterIncWeight v :=
    exactTruncatedDist_eq_of_bellman
      (by
        intro e a h
        fin_cases e <;> (dsimp [esAfterIncWeight, esEdges0] at h; cases h) <;> decide)
      rfl
      (fun v => by fin_cases v <;> decide)
      (by
        intro e a h
        fin_cases e <;> (dsimp [esAfterIncWeight, esEdges0] at h; cases h) <;> decide)
      (fun v hv hle => by
        fin_cases v
        · exact absurd rfl hv
        · exact ⟨0, ⟨0, 1, 1⟩, rfl, rfl, rfl⟩
        · exact ⟨3, ⟨3, 2, 1⟩, rfl, rfl, rfl⟩
        · exact ⟨2, ⟨0, 3, 5⟩, rfl, rfl, rfl⟩
        · exact absurd hle (by decide))
  simp only [List.map_cons, List.map_nil, ← h0, ← h1, ← h2]
  decide

private theorem esStep {s : DecrementalSSSPState 5 6} {x : Data rES} (o : DecrementalSSSPOp 5 6)
    (hr : esSampleImpl.rep s x) (hv : (decrementalSSSPSpec 5 6 5).valid s o) :
    ∃ x', esSampleImpl.rep (decrementalStep s o).1 x' := by
  obtain ⟨x', s', _, _, _, hstep, _, hr', _, _⟩ := esSampleImpl.step_exec o
    (prepareRep esSampleImpl o hr hv) hv (esSampleImpl.encode_matches o x.regs)
  exact ⟨x', congrArg Prod.fst ((StateTransitionSpec.step_iff_stepFn ..).mp hstep) ▸ hr'⟩

/-- Non-vacuous concrete inhabited Word-RAM execution of `esSampleImpl`: initializes in `≤ 67`
steps via `initFresh_exec`, loads edge `0 → 1` (weight `1`), finalizes, runs the worst-case `≤ 12`
read-only `queryDist 1` certificate checking `y.regs evenShiloachSubroutine.output = 1`, then
executes concrete `increaseWeight` and `deleteEdge` updates and verifies the standalone
`Basis.standard` amortized certificate. -/
example :
    esSampleImpl.space = 102 ∧ esSampleImpl.initTime = 67 ∧ esSampleImpl.initPotential = 0 ∧
      esSampleImpl.charge esInitState (.queryDist 4) = 12 ∧
      esSampleImpl.charge (DecrementalSSSPState.empty 5 6 6 0) (.loadEdge 0 0 1 1) = 40 ∧
      Nonempty (Amortized (esSampleImpl.toStandard.toCertificate
          (evenShiloachResultRecoding (0 : Fin 5) (by decide) (by decide))
          (evenShiloachResultRecoding_ready (0 : Fin 5) (by decide) (by decide))).impl
        DynamicProgram.OperationTrace.instructions
        (fun _ x => esSampleImpl.toStandard.potential x)
        (fun s o => esSampleImpl.toStandard.charge s o + 1 + 1)) ∧
      ∃ (t_init : ℕ) (s : DecrementalSSSPState 5 6) (x y z : Data rES) (k : ℕ),
        t_init ≤ 67 ∧ esSampleImpl.rep s x ∧
        Exec 16 evenShiloachSubroutine.code x y k ∧ k ≤ 12 ∧ y.mem = x.mem ∧
        esSampleImpl.rep s y ∧ y.regs evenShiloachSubroutine.output = 1 ∧
        esSampleImpl.decode (.queryDist 1) y.regs = some (exactTruncatedDist s 1) ∧
        esSampleImpl.rep (decrementalStep (decrementalStep s (.increaseWeight 0 3)).1
          (.deleteEdge 0)).1 z := by
  let d₀ : Data rES :=
    ⟨fun r => if r = ⟨42, by decide⟩ then 5 else if r = ⟨43, by decide⟩ then 6
      else if r = ⟨44, by decide⟩ then 6 else 0, fun _ => 0⟩
  have hd₀ : d₀.Bounded 16 :=
    ⟨fun r => by fin_cases r <;> decide, fun _ => by change Fits 16 0; decide⟩
  obtain ⟨x₀, ⟨t_init, ht_init, _⟩, _, hrep₀, _, _⟩ := esSampleImpl.initFresh_exec hd₀
    (by simp [d₀]) (fun j => by fin_cases j <;> simp [d₀]) (fun _ _ => rfl)
  rw [evenShiloachImpl_initTime] at ht_init
  let opLoad : DecrementalSSSPOp 5 6 := .loadEdge 0 0 1 1
  let s₂ := (decrementalStep
    (decrementalStep (DecrementalSSSPState.empty 5 6 6 0) opLoad).1 .finalize).1
  obtain ⟨x₁, hrep₁⟩ := esStep opLoad hrep₀
    (by simp [decrementalValid, DecrementalSSSPState.empty, opLoad])
  obtain ⟨x₂, hrep₂⟩ := esStep .finalize hrep₁
    (by simp [decrementalValid, decrementalStep, DecrementalSSSPState.empty, opLoad])
  have hvQ : (decrementalSSSPSpec 5 6 5).valid s₂ (.queryDist 1) := by
    simp [s₂, decrementalValid, decrementalStep]
  have hrepQ := prepareRep esSampleImpl (.queryDist 1) hrep₂ hvQ
  obtain ⟨y, k, he, hk, hm, hrepY, _, hd⟩ := evenShiloach_queryDist_worstCase (0 : Fin 5)
    (by decide) (by decide) 1 hrepQ hvQ (esSampleImpl.encode_matches (.queryDist 1) x₂.regs)
  have hout : y.regs evenShiloachSubroutine.output = 1 := by
    have hdec := hd
    rw [evenShiloachImpl_decode] at hdec
    have hle : exactTruncatedDist s₂ 1 ≤ 1 :=
      exactTruncatedDist_le_of_weightedReach (.step (0 : Fin 6) ⟨0, 1, 1⟩ .refl
        (by simp [s₂, decrementalStep, opLoad]) rfl rfl (by decide) (by decide))
    have hne0 : exactTruncatedDist s₂ 1 ≠ 0 := fun h0 => by
      have hr := weightedReach_exactTruncatedDist (s := s₂) (v := 1) (by rw [h0]; decide)
      rw [h0] at hr
      generalize hd0 : (0 : ℕ) = d at hr
      cases hr with
      | step _ _ _ _ _ _ hw _ => omega
    have hdist : exactTruncatedDist s₂ 1 = 1 := by omega
    rw [evenShiloachSubroutine_output, ← hdist]
    exact Option.some.inj hdec
  obtain ⟨x₃, hrep₃⟩ := esStep (.increaseWeight 0 3) hrepY
    (by simp [decrementalValid, decrementalStep, opLoad])
  obtain ⟨x₄, hrep₄⟩ := esStep (.deleteEdge 0) hrep₃
    (by simp [decrementalValid, decrementalStep, opLoad])
  have hamort := esSampleImpl.toStandard.toAmortized
    (evenShiloachResultRecoding (0 : Fin 5) (by decide) (by decide))
    (evenShiloachResultRecoding_ready (0 : Fin 5) (by decide) (by decide))
  rw [evenShiloachResultRecoding_time] at hamort
  exact ⟨by
      rw [evenShiloachImpl_space]
      decide,
    evenShiloachImpl_initTime ..,
    evenShiloachImpl_initPotential ..,
    by
      rw [evenShiloachImpl_charge]
      rfl,
    by
      rw [evenShiloachImpl_charge]
      rfl,
    ⟨hamort⟩,
    ⟨t_init, _, _, y, x₄, k, ht_init, hrepQ, he, hk, hm, hrepY, hout, hd, hrep₄⟩⟩

/-! ### Part 2: Neiman-Solomon Tight `P₆` Berge Witness & Certificate Witnesses -/
private def e01 : UndirectedEdge 6 := ⟨0, 1, by decide⟩
private def e12 : UndirectedEdge 6 := ⟨1, 2, by decide⟩
private def e23 : UndirectedEdge 6 := ⟨2, 3, by decide⟩
private def e34 : UndirectedEdge 6 := ⟨3, 4, by decide⟩
private def e45 : UndirectedEdge 6 := ⟨4, 5, by decide⟩
private def p6Mate : Fin 6 → Option (Fin 6)
  | 1 => some 2 | 2 => some 1 | 3 => some 4 | 4 => some 3 | _ => none
private def p6Opt : Finset (UndirectedEdge 6) := {e01, e23, e45}
private def p6State : DynamicMatchingState 6 where
  edgeSet := {e01, e12, e23, e34, e45}
  mate := p6Mate
  mate_symm := by intro u v; fin_cases u <;> fin_cases v <;> decide
  mate_irrefl := by intro u; fin_cases u <;> decide
  mate_mem_edges := by
    intro u v hlt h
    fin_cases u <;> fin_cases v <;> simp [p6Mate, e01, e12, e23, e34, e45] at h hlt ⊢
  no_len1_aug := by
    intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  no_len3_aug := by
    intro u v huv fu fv hne hfu hfv h1 hm1 h2 hm2
    fin_cases u <;> fin_cases v <;> simp [p6Mate] at huv
    all_goals fin_cases fu <;> fin_cases fv <;>
      simp [p6Mate, e01, e12, e23, e34, e45] at hne hfu hfv hm1 hm2
private abbrev nsSampleImpl :=
  neimanSolomonImpl (n := 6) (mCap := 5) (w := 16) (base := 0) (by decide) (by decide)
example :
    2 * p6Opt.card ≤ 3 * ((Finset.univ.filter fun u : Fin 6 => (p6State.mate u).isSome).card / 2) ∧
    2 * p6Opt.card = 6 ∧
    3 * ((Finset.univ.filter fun u : Fin 6 => (p6State.mate u).isSome).card / 2) = 6 := by
  have hcard : p6Opt.card = 3 := by
    rw [p6Opt, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp [e01, e23, e45]
  refine ⟨two_mul_opt_le_three_mul_card_of_no_len3_aug p6State p6Opt
    (by intro e he; simp only [p6Opt, p6State, Finset.mem_insert, Finset.mem_singleton] at he ⊢
        rcases he with rfl | rfl | rfl <;> simp)
    (by intro a ha b hb hab; simp only [p6Opt, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          simp [e01, e23, e45] at hab ⊢), by omega, by decide⟩
/-- Sparse-regime witness: `neimanSolomonCharge` depends only on `|E|`, not on `n`. -/
private theorem neimanSolomonCharge_sparse_n_independent (sS : DynamicMatchingHandleState 10 8)
    (sH : DynamicMatchingHandleState 1000000 8) (hC : sS.edgeSet.card = sH.edgeSet.card)
    (eid : Fin 8) (eS : UndirectedEdge 10) (eH : UndirectedEdge 1000000) :
    neimanSolomonCharge sS (.insertEdge eid eS) = neimanSolomonCharge sH (.insertEdge eid eH) ∧
    neimanSolomonCharge sS (.deleteEdge eid) = neimanSolomonCharge sH (.deleteEdge eid) := by
  simp [neimanSolomonCharge, hC]
private theorem ns_single_e01_edgeSet (s₁ : DynamicMatchingHandleState 6 5)
    (hH : s₁.handles =
      Function.update (DynamicMatchingHandleState.empty 6 5).handles 0 (some e01)) :
    s₁.edgeSet = {e01} := by
  ext e
  rw [s₁.mem_edgeSet_iff, hH, Finset.mem_singleton]
  exact ⟨fun ⟨eid, h⟩ => by
      by_cases h0 : eid = 0
      · subst h0
        simpa using h.symm
      · simp [Function.update_of_ne h0, DynamicMatchingHandleState.empty] at h,
    fun h => ⟨0, by simp [h]⟩⟩
private theorem ns_single_e01_mate (s₁ : DynamicMatchingHandleState 6 5)
    (hH : s₁.handles =
      Function.update (DynamicMatchingHandleState.empty 6 5).handles 0 (some e01)) :
    s₁.mate 0 = some 1 ∧
      (Finset.univ.filter fun v : Fin 6 => (s₁.mate v).isSome).card / 2 = 1 := by
  have hmem_e01 : ∀ e, e ∈ s₁.edgeSet ↔ e = e01 := fun e => by
    rw [ns_single_e01_edgeSet s₁ hH, Finset.mem_singleton]
  have hmate_only : ∀ u v : Fin 6, s₁.mate u = some v → (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) :=
    fun u v huv => by
      have hne : u ≠ v := fun h => by
        subst h
        exact s₁.mate_irrefl u huv
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := (hmem_e01 _).mp (s₁.mate_mem_edges u v hlt huv)
        exact Or.inl ⟨congrArg UndirectedEdge.lo h, congrArg UndirectedEdge.hi h⟩
      · have h := (hmem_e01 _).mp (s₁.mate_mem_edges v u hgt (s₁.mate_symm u v huv))
        exact Or.inr ⟨congrArg UndirectedEdge.hi h, congrArg UndirectedEdge.lo h⟩
  have hmate0 : s₁.mate 0 = some 1 := by
    rcases s₁.no_len1_aug e01 ((hmem_e01 e01).mpr rfl) with h0 | h1
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h0
      rcases hmate_only 0 v hv with ⟨_, rfl⟩ | ⟨h, _⟩
      · exact hv
      · exact absurd h (by decide)
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h1
      rcases hmate_only 1 v hv with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact absurd h (by decide)
      · exact s₁.mate_symm 1 0 hv
  refine ⟨hmate0, ?_⟩
  have hfilt : (Finset.univ.filter fun v : Fin 6 => (s₁.mate v).isSome) = {0, 1} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hv
      rcases hmate_only v w hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    · rcases hv with rfl | rfl
      · simp [hmate0]
      · simp [s₁.mate_symm 0 1 hmate0]
  rw [hfilt]
  decide

/-- Zeroed starting configuration of `nsSampleImpl`, holding `n = 6` and `mCap = 5`. -/
private def nsSampleStart : Data rNS :=
  ⟨fun r => if r = ⟨0, by decide⟩ then 6 else if r = ⟨1, by decide⟩ then 5 else 0, fun _ => 0⟩
private theorem nsSampleStart_bounded : nsSampleStart.Bounded 16 :=
  ⟨fun r => by fin_cases r <;> decide, fun _ => by change Fits 16 0; decide⟩

/-- `neimanSolomon_runsOps_amortized` on a concrete valid history: inserting and then deleting one
edge from the empty graph costs at most `6401 + 7201` instructions after initialization. -/
example : ∃ pc₀ x₀ t_init tr s_fin z t_ops,
    Runs 16 neimanSolomonSubroutine.initFreshProg ⟨0, nsSampleStart⟩ ⟨pc₀, x₀⟩ t_init ∧
    nsSampleImpl.RunsOps nsSampleImpl.prepareRegs (DynamicMatchingHandleState.empty 6 5) x₀
      [.insertEdge 0 e01, .deleteEdge 0] tr s_fin z t_ops ∧
    t_init ≤ 38 ∧ t_ops ≤ 13602 := by
  obtain ⟨pc₀, x₀, t_init, tr, s_fin, z, t_ops, hinit, _, hruns, hops, hvalid, ht_init, ht_ops⟩ :=
    neimanSolomon_runsOps_amortized (n := 6) (mCap := 5) (w := 16) (base := 0) (by decide)
      (by decide) nsSampleStart_bounded (by simp [nsSampleStart])
      (fun j => by fin_cases j <;> simp [nsSampleStart]) (fun _ _ => rfl)
      [.insertEdge 0 e01, .deleteEdge 0] (by
        refine ⟨by simp [dynamicMatchingSpec, dynamicMatchingValid,
          DynamicMatchingHandleState.empty, DynamicMatchingState.empty], fun s₁ _ hstep => ⟨?_,
            fun _ _ _ => trivial⟩⟩
        simp [dynamicMatchingSpec, dynamicMatchingValid, hstep.1])
  refine ⟨pc₀, x₀, t_init, tr, s_fin, z, t_ops, hinit, hruns, ht_init, ht_ops.trans ?_⟩
  match tr, hops, hvalid with
  | [⟨o₁, _, s₁⟩, ⟨o₂, _, _⟩], hops, .cons _ _ hstep₁ _ =>
    obtain ⟨h₁, hrest⟩ := List.cons.inj hops
    obtain rfl : o₁ = .insertEdge 0 e01 := h₁
    obtain rfl : o₂ = .deleteEdge 0 := (List.cons.inj hrest).1
    have hcard : s₁.edgeSet.card = 1 := by
      rw [ns_single_e01_edgeSet s₁ hstep₁.1]
      rfl
    simp [StateTransitionSpec.totalCostTranscript, neimanSolomonCharge, hcard,
      (Nat.sqrt_eq 2 : Nat.sqrt 4 = 2), DynamicMatchingHandleState.empty,
      DynamicMatchingState.empty]

/-- Non-vacuous concrete inhabited Word-RAM execution of `nsSampleImpl`: initializes in `≤ 38`
steps via `initFresh_exec`, inserts edge `e01` via `step_exec`, checks concrete output register
values for both `matchedMate 0` (`2`) and `matchingSize` (`1`), executes a concrete `deleteEdge 0`
step, and verifies the standalone `Basis.standard` amortized certificate. -/
example :
    nsSampleImpl.space = 90 ∧ nsSampleImpl.initTime = 38 ∧ nsSampleImpl.initPotential = 0 ∧
      nsSampleImpl.charge (DynamicMatchingHandleState.empty 6 5) (.matchedMate 0) = 10 ∧
      nsSampleImpl.charge (DynamicMatchingHandleState.empty 6 5) .matchingSize = 8 ∧
      Nonempty (Amortized (nsSampleImpl.toStandard.toCertificate
          (neimanSolomonResultRecoding (by decide) (by decide))
          (neimanSolomonResultRecoding_ready (by decide) (by decide))).impl
        DynamicProgram.OperationTrace.instructions
        (fun _ x => nsSampleImpl.toStandard.potential x)
        (fun s o => nsSampleImpl.toStandard.charge s o + 7 + 1)) ∧
      ∃ (t_init : ℕ) (s s₂ : DynamicMatchingHandleState 6 5) (xM yM xS yS z : Data rNS)
        (kM kS : ℕ),
        t_init ≤ 38 ∧ nsSampleImpl.rep s xM ∧ nsSampleImpl.rep s xS ∧
        Exec 16 neimanSolomonSubroutine.code xM yM kM ∧ kM ≤ 10 ∧ yM.mem = xM.mem ∧
        nsSampleImpl.rep s yM ∧ yM.regs neimanSolomonSubroutine.output = 2 ∧
        nsSampleImpl.decode (.matchedMate 0) yM.regs = some (s.mate 0) ∧
        Exec 16 neimanSolomonSubroutine.code xS yS kS ∧ kS ≤ 8 ∧ yS.mem = xS.mem ∧
        nsSampleImpl.rep s yS ∧ yS.regs neimanSolomonSubroutine.output = 1 ∧
        nsSampleImpl.decode .matchingSize yS.regs =
          some ((Finset.univ.filter fun v : Fin 6 => (s.mate v).isSome).card / 2) ∧
        nsSampleImpl.rep s₂ z ∧ s₂.handles 0 = none := by
  obtain ⟨x₀, ⟨t_init, ht_init, _⟩, _, hrep₀, _, _⟩ := nsSampleImpl.initFresh_exec
    nsSampleStart_bounded (by simp [nsSampleStart])
    (fun j => by fin_cases j <;> simp [nsSampleStart]) (fun _ _ => rfl)
  rw [neimanSolomonImpl_initTime] at ht_init
  let opIns : DynamicMatchingOp 6 5 := .insertEdge 0 e01
  have hvIns : (dynamicMatchingSpec 6 5).valid (DynamicMatchingHandleState.empty 6 5) opIns := by
    simp [dynamicMatchingSpec, dynamicMatchingValid, DynamicMatchingHandleState.empty,
      DynamicMatchingState.empty, opIns]
  obtain ⟨x₁, s₁, _, _, _, hstep₁, _, hrep₁, _, _⟩ := nsSampleImpl.step_exec opIns
    (prepareRep nsSampleImpl opIns hrep₀ hvIns) hvIns (nsSampleImpl.encode_matches opIns x₀.regs)
  obtain ⟨hmate0, hcard1⟩ := ns_single_e01_mate s₁ hstep₁.1
  have hrepM := prepareRep nsSampleImpl (.matchedMate 0) hrep₁ trivial
  have hrepS := prepareRep nsSampleImpl .matchingSize hrep₁ trivial
  obtain ⟨y₁, k₁, he₁, hk₁, hm₁, hrepY₁, _, hd₁⟩ := neimanSolomon_matchedMate_worstCase (by decide)
    (by decide) 0 hrepM (nsSampleImpl.encode_matches (.matchedMate 0) x₁.regs)
  have houtM : y₁.regs neimanSolomonSubroutine.output = 2 := by
    have hdec := hd₁
    rw [neimanSolomonImpl_decode, hmate0] at hdec
    dsimp only [neimanSolomonDecode] at hdec
    split_ifs at hdec with h0 hlt
    · cases hdec
    · have hv : y₁.regs ⟨28, by decide⟩ - 1 = 1 :=
        congrArg Fin.val (Option.some.inj (Option.some.inj hdec))
      rw [neimanSolomonSubroutine_output]
      omega
  obtain ⟨y₂, k₂, he₂, hk₂, hm₂, hrepY₂, _, hd₂⟩ := neimanSolomon_matchingSize_worstCase (by decide)
    (by decide) hrepS (nsSampleImpl.encode_matches .matchingSize x₁.regs)
  have houtS : y₂.regs neimanSolomonSubroutine.output = 1 := by
    have hdec := hd₂
    rw [neimanSolomonImpl_decode, hcard1] at hdec
    rw [neimanSolomonSubroutine_output]
    exact Option.some.inj hdec
  have hvDel : (dynamicMatchingSpec 6 5).valid s₁ (.deleteEdge 0) := by
    simp [dynamicMatchingSpec, dynamicMatchingValid, hstep₁.1]
  obtain ⟨x₂, s₂, _, _, _, hstep₂, _, hrep₂, _, _⟩ := nsSampleImpl.step_exec (.deleteEdge 0)
    (prepareRep nsSampleImpl (.deleteEdge 0) hrepY₂ hvDel) hvDel
    (nsSampleImpl.encode_matches (.deleteEdge 0) y₂.regs)
  have hamort := nsSampleImpl.toStandard.toAmortized
    (neimanSolomonResultRecoding (by decide) (by decide))
    (neimanSolomonResultRecoding_ready (by decide) (by decide))
  rw [neimanSolomonResultRecoding_time] at hamort
  exact ⟨by
      rw [neimanSolomonImpl_space]
      decide,
    neimanSolomonImpl_initTime ..,
    neimanSolomonImpl_initPotential ..,
    by
      rw [neimanSolomonImpl_charge]
      rfl,
    by
      rw [neimanSolomonImpl_charge]
      rfl,
    ⟨hamort⟩,
    ⟨t_init, s₁, s₂, _, y₁, _, y₂, x₂, k₁, k₂, ht_init, hrepM, hrepS, he₁, hk₁, hm₁, hrepY₁,
      houtM, hd₁, he₂, hk₂, hm₂, hrepY₂, houtS, hd₂, hrep₂, by simp [hstep₂.1]⟩⟩

end Cslib.DataStructure.DynamicGraph.Tests
