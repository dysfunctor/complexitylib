/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Tasks
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Extend
import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.MatrixFacts

/-!
# The rewards of the stages

The rewards of the stages that fit into the field are those of the exact hierarchy. They are in the
unit interval, and along primary copies they approach the solution.

## Main results

* `rewardVec_mem_Icc`: the rewards are in the unit interval.
* `sub_rewardVec_mem_Icc`: the rewards approach the solution.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Finset Cslib Cslib.Probability

variable {HP : FourthRootHierarchyParams 16 1 16 32 8}

/-! ### The hierarchy on the vertices -/

section Exact

variable (B : HierarchyBase HP) (P : ℕ) [Fact P.Prime]

/-- The channels of the stages, on their vertices. -/
private def vertexMask (l : ℕ) (A : FrameChannel P 4 1) (v : Fin (B.n * (HP.m + 1) ^ l)) : Prop :=
  frameMask P l A ((v.val : ℕ) : ZMod P)

open Classical in
/-- The projections of the hierarchy. -/
private noncomputable def exactProj (l : ℕ) : Matrix (Fin (B.size (l + 1))) (Fin (B.size l)) ℝ :=
  hierarchyProj HP.toHierarchyParams (radixCopyEquiv B.n HP.m) (vertexMask B P) (vertexMask B P)
    B.matrix l

open Classical in
/-- The corrections of the hierarchy. -/
private noncomputable def exactCorr (l : ℕ) : Matrix (Fin (B.size l)) (Fin (B.size l)) ℝ :=
  hierarchyCorrection HP.toHierarchyParams (radixCopyEquiv B.n HP.m) (vertexMask B P)
    (vertexMask B P) B.matrix l

/-- The rewards of the hierarchy. -/
private noncomputable def exactReward (e : Fin (B.size 0) → ℝ) (l : ℕ) : Fin (B.size l) → ℝ :=
  rewardTransport (V := fun l => Fin (B.size l)) (exactProj B P) (exactCorr B P) l *ᵥ e

variable {B P}

/-- The corrections of a stage, by those on its vertices. -/
private theorem corrE_eq_extend {l : ℕ} (h : B.size l ≤ P) :
    B.corrE P l HP.k = extendBlock (B.embed P l h) (B.embed P l h) (exactCorr B P l) := by
  classical
  have hc : exactCorr B P l = HP.correction (vertexMask B P l) (vertexMask B P l)
      ((16 : ℝ)⁻¹ ^ l) (B.exact P l) := hierarchyCorrection_eq _ _ _ _ _ _
  rw [HierarchyBase.corrE, correctionIter_last, HierarchyBase.stage_eq h,
    HP.correction_extendBlock _ _ _ _ (FourthRootHierarchyParams.NormalizedRow.rank_pos HP),
    rate_eq_source_grid, hc]
  rfl

open Classical in
/-- The weights of the copies of a vertex. -/
private theorem detectorWeight_embed {l : ℕ} (h : B.size l ≤ P) (j : Fin (HP.m + 1))
    (c : Fin (B.size l)) : detectorWeight HP.κ (B.detMax P l HP.k) j (B.embed P l h c) =
      HP.weight
        (fun (A : FrameChannel P 4 1) (v : Fin (B.size l)) => frameMask P l A (v.val : ZMod P))
        (fun (A : FrameChannel P 4 1) (v : Fin (B.size l)) => frameMask P l A (v.val : ZMod P))
        ((16 : ℝ)⁻¹ ^ l) (B.exact P l) j c := by
  rw [weight_eq, detectorWeight, detectorWeight, detMax_last, HierarchyBase.pilotVec_embed h,
    rate_eq_source_grid]

/-- **The rewards of the stages that fit** are those of the hierarchy, extended by zero. -/
private theorem rewardVec_eq_extend (e : Fin (B.size 0) → ℝ) (h0 : B.size 0 ≤ P) {l : ℕ}
    (hl : B.size l ≤ P) : rewardVec B (Function.extend (B.embed P 0 h0) e 0) l =
      Function.extend (B.embed P l hl) (exactReward B P e l) 0 := by
  classical
  induction l with
  | zero =>
    have h1 : exactReward B P e 0 = e := by
      rw [exactReward, rewardTransport]
      exact one_mulVec e
    rw [h1]
    rfl
  | succ l ih =>
    have hl' : B.size l ≤ P := le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ l))) hl
    funext x
    rw [rewardVec, ih hl', corrE_eq_extend hl']
    by_cases hx : ∃ a, B.embed P (l + 1) hl a = x
    · obtain ⟨a, rfl⟩ := hx
      let c : Fin (B.size l) := (ofLex (radixCopyEquiv B.n HP.m l a)).1
      have hc : HierarchyBase.parent HP (B.embed P (l + 1) hl a) = B.embed P l hl' c :=
        HierarchyBase.parent_embed hl hl' a
      rw [(B.embed P (l + 1) hl).injective.extend_apply, hc, HierarchyBase.symbol_embed hl,
        (B.embed P l hl').injective.extend_apply, detectorWeight_embed]
      have hsum : ∑ z, extendBlock (B.embed P l hl') (B.embed P l hl') (exactCorr B P l)
          (B.embed P l hl' c) z *
            Function.extend (B.embed P l hl') (exactReward B P e l) 0 z =
          (exactCorr B P l *ᵥ exactReward B P e l) c := by
        let f := B.embed P l hl'
        have hsub := submatrix_extendBlock f.injective f.injective (exactCorr B P l)
        have hmul := congrFun
          (mulVec_extend_zero f.injective (extendBlock f f (exactCorr B P l))
            (exactReward B P e l)) (f c)
        have hrow : (extendBlock f f (exactCorr B P l)).submatrix id f (f c) =
            exactCorr B P l c := congrFun hsub c
        simpa only [mulVec, dotProduct, hrow] using hmul
      rw [hsum]
      have hstep : exactReward B P e (l + 1) = exactProj B P l *ᵥ
          (exactReward B P e l + exactCorr B P l *ᵥ exactReward B P e l) :=
        rewardTransport_succ_mulVec (V := fun l => Fin (B.size l)) (P := exactProj B P)
          (E := exactCorr B P) e l
      rw [hstep]
      exact (hierarchyProj_mulVec HP.toHierarchyParams (radixCopyEquiv B.n HP.m) (vertexMask B P)
        (vertexMask B P) B.matrix l
        (exactReward B P e l + exactCorr B P l *ᵥ exactReward B P e l) a).symm
    · have hx' : ¬∃ a, B.embed P l hl' a = HierarchyBase.parent HP x := by
        rw [B.exists_embed_iff hl', not_lt]
        rw [B.exists_embed_iff hl, not_lt] at hx
        exact size_le_parent hx
      rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx',
        sum_eq_zero fun z _ => by rw [extendBlock_eq_zero _ (Or.inl hx'), zero_mul]]
      simp

end Exact

/-! ### The bounds -/

section Final

variable {B : HierarchyBase HP} {P L : ℕ} [Fact P.Prime] {Hz : Horizon P}

/-- **The rewards are in the unit interval**, at every stage that fits, if `e` is nonnegative and
the solution `p` of `(1 - S) p = e` is in the unit interval. -/
theorem rewardVec_mem_Icc (hL : B.Fits Hz L) (h0 : B.size 0 ≤ P) {p e : Fin (B.size 0) → ℝ}
    (hp : (1 - B.matrix) *ᵥ p = e) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (he : 0 ≤ e) (x : ZMod P) :
    rewardVec B (Function.extend (B.embed P 0 h0) e 0) L x ∈ Set.Icc 0 1 := by
  classical
  rw [rewardVec_eq_extend e h0 hL.size_le]
  by_cases hx : ∃ a, B.embed P L hL.size_le a = x
  · obtain ⟨a, rfl⟩ := hx
    rw [(B.embed P L hL.size_le).injective.extend_apply]
    exact hierarchyReward_mem_Icc (P := HP.toHierarchyParams) (e := radixCopyEquiv B.n HP.m)
      (X := vertexMask B P) (Y := vertexMask B P) (S := B.matrix)
      (fun l a b => radixCopyEquiv_lt B.n HP.m l)
      (fun l hl => HierarchyBase.exact_channels (hL.mono hl.le)) (by norm_num)
      B.upper B.nonneg B.row hp hp0 hp1 (by norm_num) he a
  · rw [Function.extend_apply' _ _ _ hx]
    exact ⟨le_rfl, zero_le_one⟩

variable (B) in
/-- The primary copy of a vertex. -/
noncomputable def primary (x : Fin (B.size 0)) (l : ℕ) : Fin (B.size l) :=
  primaryCopy HP.toHierarchyParams (V := fun l => Fin (B.n * (HP.m + 1) ^ l))
    (radixCopyEquiv B.n HP.m) x l

/-- The number of the primary copy of a vertex. -/
theorem primary_val (B : HierarchyBase HP) (x : Fin (B.size 0)) (l : ℕ) :
    (primary B x l).val = x.val * (HP.m + 1) ^ l := by
  induction l with
  | zero =>
    have h0 : (primary B x 0).val = x.val :=
      congrArg Fin.val (primaryCopy_zero HP.toHierarchyParams
        (V := fun l => Fin (B.n * (HP.m + 1) ^ l)) (radixCopyEquiv B.n HP.m) x)
    rw [h0, pow_zero, mul_one]
  | succ l ih =>
    have h := radixCopyEquiv_val B.n HP.m l (primary B x (l + 1))
    have he : radixCopyEquiv B.n HP.m l (primary B x (l + 1)) = toLex (primary B x l, 0) :=
      (congrArg (radixCopyEquiv B.n HP.m l)
        (primaryCopy_succ HP.toHierarchyParams (V := fun l => Fin (B.n * (HP.m + 1) ^ l))
          (radixCopyEquiv B.n HP.m) x l)).trans (Equiv.apply_symm_apply _ _)
    rw [he] at h
    have h' : (primary B x (l + 1)).val = 0 + (HP.m + 1) * (primary B x l).val := h
    rw [h', ih]
    ring

/-- **The rewards approach the solution** along primary copies. -/
theorem sub_rewardVec_mem_Icc (hL : B.Fits Hz L) (h0 : B.size 0 ≤ P) {p e : Fin (B.size 0) → ℝ}
    (hp : (1 - B.matrix) *ᵥ p = e) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : Fin (B.size 0)) :
    p x - rewardVec B (Function.extend (B.embed P 0 h0) e 0) L (B.embed P L hL.size_le
      (primary B x L)) ∈ Set.Icc 0 (B.n * ((2 : ℝ) ^ 3)⁻¹ ^ L) := by
  classical
  rw [rewardVec_eq_extend e h0 hL.size_le, (B.embed P L hL.size_le).injective.extend_apply]
  have h := sub_hierarchyReward_le (P := HP.toHierarchyParams) (e := radixCopyEquiv B.n HP.m)
    (X := vertexMask B P) (Y := vertexMask B P) (S := B.matrix) (c := 3)
    (fun l a b => radixCopyEquiv_lt B.n HP.m l)
    (fun l hl => HierarchyBase.exact_channels (hL.mono hl.le)) (by norm_num)
    B.upper B.nonneg B.row hp hp0 hp1 (by norm_num) x
  rw [Fintype.card_fin] at h
  have hn : ((B.n * (HP.m + 1) ^ 0 : ℕ) : ℝ) = B.n := by rw [pow_zero, mul_one]
  rw [hn] at h
  exact ⟨h.1, h.2⟩

end Final

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
