/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleCheck
import CslibFrontier.Tactic.RealizeRand
import CslibFrontier.Tactic.StrideOmega

/-!
# Non-Root Node-Seed Rejection Sampler on the Word RAM

Intermediate Word-RAM realization building block toward `#5349` ([LiLiangYuZhou2024],
Section 5.5, Algorithm 4, `arXiv:2310.20536v1`, PDF p. 34 / printed p. 33). Builds atop
`SeedSampleCheck`, `SeedSampleBase`, `DfsCoordSpec`, `BitstreamSample`, and `RejectionLoop` to
realize the non-root (`1 ≤ ℓ ≤ depth`) Las Vegas node-seed rejection sampler on the Word RAM:

* `NodeSeedTrialInput`, `encNodeSeedTrialInput`: `62`-word trial input record combining
  `NodeSeedCheckEnv` with `SampleBitEnv` and `(seedBitOff, seedBits)`.
* `exists_sampleNodeSeed_code`: parameter-free (`¬ReadsWidth`) `Code .standard` emitter returning
  a uniformly distributed good node seed from `goodNodeSeeds P (j + 1) S_prim` in expected time
  `O(nodeHashSeedBits (j + 1) + checkNodeSeedCost P (j + 1) n_clmul env)` for every
  `1 ≤ j + 1 ≤ depth`, assuming `P.ConcentrationReady` (proved for `canonicalSchedule`) and the
  stated layout and readiness premises.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSample.NodeSeedTrialInput`,
  `encNodeSeedTrialInput`: `62`-word trial input record and `WordEncoding`.

## Main results

* `exists_sampleNodeSeed_code`: width-free (`¬ReadsWidth`) `Code .standard` Las Vegas rejection
  sampler returning a uniformly distributed good node seed for `1 ≤ j + 1 ≤ depth`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSample

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy Cslib.DataStructure.Dictionary.WordRAM
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RouterEvalProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleCheck
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.TrinomialEvalProg
open Cslib.Probability Finset
open scoped ENNReal

/-! ## Section 1: Trial Input, Internal Trial Budget, and `RealizesRand` Certificate -/

private def nodeSeedTrialBudget (env : NodeSeedCheckEnv) : ℕ :=
  env.rs.len * (trinomialEvalCost env.tp.halfLimbs env.tp.kDeg + 114) + 4 * env.rs.cntWords +
    24 * 2 ^ env.rs.radBits + if env.isInner = 1 then
      6 * env.cnt.numBuckets + env.rs.len * (routerRoundCost env.rp + 8) else 0

private theorem nodeSeedTrialBudget_eq {P : TreeSchedule}
    {j w streamBase nodeBitOff clmulBase scratchBase n_clmul : ℕ}
    {env : NodeSeedCheckEnv}
    (htp : env.tp = mkIdTriParams P (j + 1) w streamBase nodeBitOff clmulBase scratchBase n_clmul)
    (his : env.isInner = if j + 1 < P.depth then 1 else 0)
    (hrp : j + 1 < P.depth → env.rp = mkRouterEvalParams P (j + 1) w streamBase
      (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits (j + 1))
        (P.idCompRightUniv (j + 1))) clmulBase scratchBase n_clmul)
    (hnb : j + 1 < P.depth → env.cnt.numBuckets = 2 ^ P.branchBits (j + 1)) :
    nodeSeedTrialBudget env = checkNodeSeedCost P (j + 1) n_clmul env := by
  dsimp only [nodeSeedTrialBudget, checkNodeSeedCost]
  have htr : trinomialEvalCost env.tp.halfLimbs env.tp.kDeg =
      idCompressorCostBound P (j + 1) n_clmul := by
    rw [htp]
    rfl
  rw [htr]
  by_cases hlt : j + 1 < P.depth
  · rw [ite_eq_left (his.trans (ite_eq_left hlt)), ite_eq_left hlt, hnb hlt, hrp hlt,
      routerRoundCost_eq_bound]
  · rw [ite_eq_right ((his.trans (ite_eq_right hlt)).symm ▸ zero_ne_one), ite_eq_right hlt]

/-- `62`-word input record for a single randomized non-root node-seed trial (`1 ≤ ℓ ≤ depth`). -/
structure NodeSeedTrialInput where
  /-- Deterministic non-root node-seed checker environment. -/
  env : NodeSeedCheckEnv
  /-- Bitstream sampler environment. -/
  sb : SampleBitEnv
  /-- Starting bit offset of the sampled node hash seed (`nodeBitOff`). -/
  seedBitOff : ℕ
  /-- Number of bits to sample (`P.nodeHashSeedBits ℓ`). -/
  seedBits : ℕ
  deriving DecidableEq

/-- Faithful `62`-word register encoding of `NodeSeedTrialInput`. -/
word_enc_structure encNodeSeedTrialInput : NodeSeedTrialInput where
  env : encNodeSeedCheckEnv,
  sb : encSampleBitEnv,
  seedBitOff : wordWords,
  seedBits : wordWords

instance : WordEncoding NodeSeedTrialInput := ⟨62, encNodeSeedTrialInput⟩

private def trialNodeSeedGenProg : NodeSeedTrialInput → ProbOracleComp Memory.Op.Result ℕ
  | d => do
    let _ ← sampleBitsLoopGenProg ((d.sb, d.seedBitOff), d.seedBits)
    OracleComp.liftRight (checkNodeSeedGenProg d.env)

private def TrialNodeSeedPre (w : ℕ) : NodeSeedTrialInput → Memory.State → Prop
  | d, s =>
    SampleBitsLoopPre w ((d.sb, d.seedBitOff), d.seedBits) s ∧
    ∀ a s', (a, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoopGenProg ((d.sb, d.seedBitOff), d.seedBits)) s).support →
      CheckNodeSeedPre w d.env s' ∧
      memoryCost (checkNodeSeedGenProg d.env) s' ≤ nodeSeedTrialBudget d.env

private theorem realizesRand_trialNodeSeed :
    RealizesRand .exact trialNodeSeedGenProg
      (WordEncoding.encode (α := NodeSeedTrialInput))
      (WordEncoding.encode (α := ℕ))
      TrialNodeSeedPre
      (fun d _ => d.seedBits * 7 + nodeSeedTrialBudget d.env + 1)
      (fun d _ => d.seedBits) := by
  have hs := realizesRand_sampleBitsLoopGen
  have hc := realizes_checkNodeSeed.toRand
  realize
  all_goals (
    first
      | exact (fun a s' hsup => (h.2 a s' hsup).1)
      | exact Nat.le_trans (Nat.add_le_add_left
          (pathMax_le_iff (w := w).mpr fun a s' hsup => (h.2 a s' hsup).2) _) (Nat.le_succ _))

/-! ## Section 2: Uniform Rejection Sampler via `seedSample_rejectionLoop` -/

private structure NodeTrialCtx (P : TreeSchedule) where
  w : ℕ
  totalBits : ℕ
  streamBase : ℕ
  nodeBitOff : ℕ
  clmulBase : ℕ
  scratchBase : ℕ
  n_clmul : ℕ
  itemsBitOff : ℕ
  itemStride : ℕ
  xRRelOff : ℕ
  xRBits : ℕ
  cntBitOff : ℕ
  cntBits : ℕ
  j : ℕ
  rs : RadixSortEnv
  rp : RouterEvalParams
  hℓ : j + 1 ≤ P.depth
  hdisj_st_cl : Disjoint (Set.Ico streamBase (streamBase + packedWords totalBits 1 w))
    (Set.Ico clmulBase (clmulBase + packedWords (2 ^ (2 * clmulChunkBits n_clmul))
      (2 * clmulChunkBits n_clmul) w))
  hseed_bd : nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ totalBits
  hxr_w : xRBits ≤ w
  hxl_le : P.idBits (j + 1) ≤ itemStride
  hxr_le : xRRelOff + xRBits ≤ itemStride
  hitems_bd : itemsBitOff + rs.len * itemStride < totalBits
  hdisj_seed_it : nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ itemsBitOff ∨
    itemsBitOff + rs.len * itemStride ≤ nodeBitOff
  hrs_kb : rs.keyBits = P.idBits (j + 1)
  hrs_cov : rs.keyBits ≤ 4 * rs.radBits
  hdisj_cl_rs : Disjoint rs.workReg (Set.Ico clmulBase (clmulBase + packedWords
    (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w))
  hdisj_st_rs : Disjoint rs.workReg
    (Set.Ico streamBase (streamBase + packedWords totalBits 1 w))
  hdisj_tri_rs : Disjoint rs.keysReg (triScratchSet w (mkIdTriParams P (j + 1) w streamBase
    nodeBitOff clmulBase scratchBase n_clmul))
  hrp : j + 1 < P.depth → rp = mkRouterEvalParams P (j + 1) w streamBase
    (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits (j + 1))
      (P.idCompRightUniv (j + 1))) clmulBase scratchBase n_clmul
  hcb1 : j + 1 < P.depth → 1 ≤ cntBits
  hcbw : j + 1 < P.depth → cntBits ≤ w
  hcnt_bd : j + 1 < P.depth → cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ totalBits
  hdisj_seed_cnt : j + 1 < P.depth → nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ cntBitOff ∨
    cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ nodeBitOff
  hdisj_items_cnt : j + 1 < P.depth → itemsBitOff + rs.len * itemStride ≤ cntBitOff ∨
    cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ itemsBitOff
  hlen_cb : j + 1 < P.depth → rs.len < 2 ^ cntBits

private abbrev NodeTrialCtx.env {P : TreeSchedule} (c : NodeTrialCtx P) : NodeSeedCheckEnv :=
  { tp := mkIdTriParams P (c.j + 1) c.w c.streamBase c.nodeBitOff c.clmulBase c.scratchBase
      c.n_clmul
    rs := c.rs
    rp := c.rp
    cnt := ⟨c.w, c.streamBase, c.cntBitOff, c.cntBits,
      if c.j + 1 < P.depth then 2 ^ P.branchBits (c.j + 1) else 0⟩
    w := c.w, streamBase := c.streamBase, isInner := if c.j + 1 < P.depth then 1 else 0
    itemsBitOff := c.itemsBitOff, itemStride := c.itemStride, xRRelOff := c.xRRelOff
    xLBits := P.idBits (c.j + 1), xRBits := c.xRBits
    branchBits := if c.j + 1 < P.depth then P.branchBits (c.j + 1) else 0
    maskBranch := if c.j + 1 < P.depth then 2 ^ P.branchBits (c.j + 1) - 1 else 0
    nLowNext := if c.j + 1 < P.depth then P.nLow (c.j + 2) else 0
    nHighNext := if c.j + 1 < P.depth then P.nHigh (c.j + 2) else 0 }

private def NodeTrialCtx.S_mem {P : TreeSchedule} (c : NodeTrialCtx P) : Set ℕ :=
  triScratchSet c.w c.env.tp ∪ c.rs.workReg ∪
    Set.Ico c.streamBase (c.streamBase + packedWords c.totalBits 1 c.w) ∪
    if c.j + 1 < P.depth then routerScratchSet c.w c.env.rp else ∅

private def NodeTrialCtx.MemInv {P : TreeSchedule} {r : ℕ} (c : NodeTrialCtx P)
    (frontier : Fin r) (x : Data r) (s : Memory.State) : Prop :=
  SeedEvalReady P c.w c.totalBits c.streamBase c.clmulBase c.scratchBase c.n_clmul s ∧
  (∀ a < x.regs frontier, a ∉ c.S_mem → s.mem a = x.mem a) ∧
  (∀ off width, off < c.totalBits → width ≤ c.w →
    (off + width ≤ c.nodeBitOff ∨ c.nodeBitOff + P.nodeHashSeedBits (c.j + 1) ≤ off) →
    (c.j + 1 < P.depth → off + width ≤ c.cntBitOff ∨
      c.cntBitOff + 2 ^ P.branchBits (c.j + 1) * c.cntBits ≤ off) →
    readBitsAt c.streamBase off width c.w s.mem = readBitsAt c.streamBase off width c.w x.mem)

private theorem nodeTrial_mem_chk_sub {P : TreeSchedule} (c : NodeTrialCtx P) {addr : ℕ}
    (hna : addr ∉ c.S_mem) : addr ∉ triScratchSet c.w c.env.tp ∪ c.rs.workReg ∪
    if c.j + 1 < P.depth then routerScratchSet c.w c.env.rp ∪
      Set.Ico c.streamBase (c.streamBase + packedWords c.totalBits 1 c.w) else ∅ := by
  intro h
  rcases h with (h | h) | h
  · exact hna (Or.inl (Or.inl (Or.inl h)))
  · exact hna (Or.inl (Or.inl (Or.inr h)))
  · split_ifs at h with hlt
    · exact h.elim (fun h => hna (Or.inr (ite_eq_left hlt ▸ h))) (fun h => hna (Or.inl (Or.inr h)))
    · exact h

private theorem nodeTrial_rt_bd {P : TreeSchedule} {j nodeBitOff totalBits : ℕ}
    (hseed_bd : nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ totalBits) (hlt : j + 1 < P.depth) :
    nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits (j + 1))
      (P.idCompRightUniv (j + 1)) + P.routerSeedBits (j + 1) ≤ totalBits := by
  have hse := nodeHashSeedBits_succ_lt_eq P hlt
  omega

private theorem nodeTrial_items_at {P : TreeSchedule} (c : NodeTrialCtx P)
    {s₁ : Memory.State} {mem_x : ℕ → ℕ}
    (hs1_rdy : SeedEvalReady P c.w c.totalBits c.streamBase c.clmulBase c.scratchBase c.n_clmul s₁)
    (hs1_bits : ∀ off width, off < c.totalBits → width ≤ c.w →
      (off + width ≤ c.nodeBitOff ∨ c.nodeBitOff + P.nodeHashSeedBits (c.j + 1) ≤ off) →
      (c.j + 1 < P.depth → off + width ≤ c.cntBitOff ∨
        c.cntBitOff + 2 ^ P.branchBits (c.j + 1) * c.cntBits ≤ off) →
      readBitsAt c.streamBase off width c.w s₁.mem = readBitsAt c.streamBase off width c.w mem_x)
    (items : Fin c.rs.len → P.PrimId (c.j + 1))
    (hitems_x : ∀ i : Fin c.rs.len,
      readBitsAt c.streamBase (c.itemsBitOff + i.val * c.itemStride)
        (P.idBits (c.j + 1)) c.w mem_x = (items i).1.val ∧
      readBitsAt c.streamBase (c.itemsBitOff + i.val * c.itemStride + c.xRRelOff)
        c.xRBits c.w mem_x = (items i).2.val) :
    ∀ i : Fin c.rs.len,
      readBitsAt c.streamBase (c.itemsBitOff + i.val * c.itemStride)
        (P.idBits (c.j + 1)) c.w s₁.mem = (items i).1.val ∧
      readBitsAt c.streamBase (c.itemsBitOff + i.val * c.itemStride + c.xRRelOff)
        c.xRBits c.w s₁.mem = (items i).2.val := fun i => by
  have hi_end : i.val * c.itemStride + c.itemStride ≤ c.rs.len * c.itemStride := by
    have hi := i.isLt
    stride_omega
  let chk (off width : ℕ) (hle : off + width ≤ c.itemsBitOff + c.rs.len * c.itemStride)
      (hge : c.itemsBitOff ≤ off) (hw : width ≤ c.w) :
      readBitsAt c.streamBase off width c.w s₁.mem = readBitsAt c.streamBase off width c.w mem_x :=
    hs1_bits off width (lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hle) c.hitems_bd) hw
      (by rcases c.hdisj_seed_it with h | h <;> [right; left] <;> omega)
      fun hlt => by rcases c.hdisj_items_cnt hlt with h | h <;> [left; right] <;> omega
  exact ⟨(chk (c.itemsBitOff + i.val * c.itemStride) (P.idBits (c.j + 1))
      (by have := c.hxl_le; omega) (Nat.le_add_right _ _)
      (hs1_rdy.idBits_lt (Nat.succ_pos _) c.hℓ).le).trans (hitems_x i).1,
    (chk (c.itemsBitOff + i.val * c.itemStride + c.xRRelOff) c.xRBits
      (by have := c.hxr_le; omega) (by omega) c.hxr_w).trans (hitems_x i).2⟩

private theorem nodeTrial_mkValid {P : TreeSchedule} (c : NodeTrialCtx P) {s₁ : Memory.State}
    (hs1_rdy : SeedEvalReady P c.w c.totalBits c.streamBase c.clmulBase c.scratchBase c.n_clmul s₁)
    (hrs_val1 : RadixSortValid c.w c.rs s₁) (items : Fin c.rs.len → P.PrimId (c.j + 1))
    (hitems_rep : ∀ i : Fin c.rs.len,
      readBitsAt c.streamBase (c.itemsBitOff + i.val * c.itemStride)
        (P.idBits (c.j + 1)) c.w s₁.mem = (items i).1.val ∧
      readBitsAt c.streamBase (c.itemsBitOff + i.val * c.itemStride + c.xRRelOff)
        c.xRBits c.w s₁.mem = (items i).2.val) :
    NodeSeedCheckValid P (c.j + 1) c.w c.totalBits c.nodeBitOff c.clmulBase c.scratchBase
      c.n_clmul c.env s₁ :=
  ⟨rfl, Nat.succ_pos _, c.hℓ, hs1_rdy, c.hrs_kb, c.hdisj_cl_rs, c.hdisj_st_rs, c.hdisj_tri_rs,
    fun hlt => by
      dsimp only [NodeTrialCtx.env]
      rw [c.hrp hlt]
      by_cases hdt : P.usesDoubleTabRouter (c.j + 1)
      · dsimp only [routerScratchSet, mkRouterEvalParams]
        rw [ite_eq_left (ite_eq_left hdt)]
        exact Set.disjoint_right.mpr fun _ h => False.elim h
      · dsimp only [routerScratchSet, mkRouterEvalParams]
        rw [ite_eq_right ((ite_eq_right hdt).symm ▸ zero_ne_one)]
        have ht := routerTrinomialStep_le_idComp P (by omega : 1 ≤ c.j + 1) hlt
        have hc : effChunkBits c.n_clmul (trinomialStep (P.routerRightUniv (c.j + 1))
            (P.branchBits (c.j + 1))) ≤ effChunkBits c.n_clmul
            (trinomialStep (P.idCompRightUniv (c.j + 1)) (P.idBits (c.j + 1))) := by
          dsimp only [effChunkBits, effLimbExp]
          exact Nat.pow_le_pow_right (by decide)
            (Nat.le_min.mpr ⟨Nat.min_le_left _ _, (Nat.min_le_right _ _).trans ht⟩)
        have hl : effHalfLimbs c.n_clmul (trinomialStep (P.routerRightUniv (c.j + 1))
            (P.branchBits (c.j + 1))) ≤ effHalfLimbs c.n_clmul
            (trinomialStep (P.idCompRightUniv (c.j + 1)) (P.idBits (c.j + 1))) := by
          dsimp only [effHalfLimbs, effLimbExp]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        exact c.hdisj_tri_rs.mono_right (Set.Ico_subset_Ico_right
          (Nat.add_le_add_left (packedWords_mono (Nat.mul_le_mul_left 6 hl) hc) _)),
    fun _ => c.hdisj_st_cl, rfl, rfl, c.hxr_w, Nat.le_trans (Nat.le_add_right _ _) c.hxr_le,
    c.hitems_bd, fun i hi => (hitems_rep ⟨i, hi⟩).2 ▸ (items ⟨i, hi⟩).2.isLt, rfl, c.hseed_bd,
    hrs_val1, c.hrs_cov, c.hrp, fun hlt => ⟨rfl, c.hcb1 hlt, c.hcbw hlt, hs1_rdy.hfit_tb,
      show c.cntBitOff + (if c.j + 1 < P.depth then 2 ^ P.branchBits (c.j + 1) else 0) *
        c.cntBits ≤ c.totalBits from (ite_eq_left hlt).symm ▸ c.hcnt_bd hlt, hs1_rdy.hfr_st⟩,
    fun _ => rfl, fun hlt => ite_eq_left hlt, c.hlen_cb, fun hlt =>
      have hse := nodeHashSeedBits_succ_lt_eq P hlt
      let idB := FeistelPerm.idCompressorSeedBits (P.idBits (c.j + 1)) (P.idCompRightUniv (c.j + 1))
      (c.hdisj_seed_cnt hlt).elim
        (fun h1 => Or.inl (show c.nodeBitOff + idB + P.routerSeedBits (c.j + 1) ≤ c.cntBitOff from
          by omega))
        (fun h2 => Or.inr (show c.cntBitOff + (if c.j + 1 < P.depth then 2 ^ P.branchBits (c.j + 1)
          else 0) * c.cntBits ≤ c.nodeBitOff + idB from
          (ite_eq_left hlt).symm ▸ h2.trans (Nat.le_add_right _ _))),
    fun hlt => ite_eq_left hlt, fun hlt => ite_eq_left hlt,
    fun hlt => ite_eq_left hlt, fun hlt => ite_eq_left hlt⟩

private theorem nodeTrial_leaf_stream_eq {P : TreeSchedule} (c : NodeTrialCtx P)
    {s₁ s₂ : Memory.State} (hlt : ¬c.j + 1 < P.depth)
    (hs1_rdy : SeedEvalReady P c.w c.totalBits c.streamBase c.clmulBase c.scratchBase c.n_clmul s₁)
    (hmod : Memory.Modifies (triScratchSet c.w c.env.tp ∪ c.rs.workReg ∪ if c.j + 1 < P.depth
      then routerScratchSet c.w c.env.rp ∪
        Set.Ico c.streamBase (c.streamBase + packedWords c.totalBits 1 c.w) else ∅) s₁ s₂)
    {addr : ℕ} (ha1 : c.streamBase ≤ addr)
    (ha2 : addr < c.streamBase + packedWords c.totalBits 1 c.w) : s₂.mem addr = s₁.mem addr := by
  have hna : addr ∉ triScratchSet c.w c.env.tp ∪ c.rs.workReg ∪ if c.j + 1 < P.depth then
      routerScratchSet c.w c.env.rp ∪
        Set.Ico c.streamBase (c.streamBase + packedWords c.totalBits 1 c.w) else ∅ := by
    rw [ite_eq_right hlt, Set.union_empty]
    rintro (h_tri | h_rs)
    · obtain ⟨_, _, _, hst_s⟩ := hs1_rdy.hid_tri_ready (c.j + 1) (Nat.succ_pos _) c.hℓ
      dsimp only [triScratchSet, NodeTrialCtx.env, mkIdTriParams] at h_tri
      obtain ⟨_, _⟩ := Set.mem_Ico.mp h_tri
      rcases hst_s with h | h <;> omega
    · exact Set.disjoint_left.mp c.hdisj_st_rs h_rs ⟨ha1, ha2⟩
  exact hmod.mem_eq_of_not_mem (lt_of_lt_of_le ha2 hs1_rdy.hfr_st) hna

private theorem nodeTrial_seed_same {P : TreeSchedule} (c : NodeTrialCtx P)
    {s₁ s₂ : Memory.State}
    (hs1_rdy : SeedEvalReady P c.w c.totalBits c.streamBase c.clmulBase c.scratchBase c.n_clmul s₁)
    (hmod : Memory.Modifies (triScratchSet c.w c.env.tp ∪ c.rs.workReg ∪ if c.j + 1 < P.depth
      then routerScratchSet c.w c.env.rp ∪
        Set.Ico c.streamBase (c.streamBase + packedWords c.totalBits 1 c.w) else ∅) s₁ s₂)
    (hc_bits : c.j + 1 < P.depth → ∀ off width, off < c.totalBits →
      (off + width ≤ c.cntBitOff ∨ c.cntBitOff + 2 ^ P.branchBits (c.j + 1) * c.cntBits ≤ off) →
      readBitsAt c.streamBase off width c.w s₂.mem = readBitsAt c.streamBase off width c.w s₁.mem) :
    extractNodeSeed P (c.j + 1) c.streamBase c.nodeBitOff c.n_clmul c.w s₂.mem =
      extractNodeSeed P (c.j + 1) c.streamBase c.nodeBitOff c.n_clmul c.w s₁.mem := by
  have hcl_le_w : clmulChunkBits c.n_clmul ≤ c.w :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt hs1_rdy.h2bTri_lt |>.le
  refine extractNodeSeed_congr_bits P
    (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_le_w)
    (fun _ _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_le_w)
    (fun hlt hdt => ⟨(hs1_rdy.dt_charBits_lt_w (nodeTrial_rt_bd c.hseed_bd hlt) hdt).le,
      (hs1_rdy.branchBits_lt hlt).le⟩) fun pos hp1 hp2 => ?_
  by_cases hlt : c.j + 1 < P.depth
  · exact hc_bits hlt pos 1 (by have := c.hseed_bd; omega)
      (by rcases c.hdisj_seed_cnt hlt with h | h <;> [left; right] <;> omega)
  · exact readBitsAt_congr (Nat.zero_lt_of_lt hs1_rdy.h2bTri_lt) (by have := c.hseed_bd; omega)
      fun addr ha1 ha2 => nodeTrial_leaf_stream_eq c hlt hs1_rdy hmod ha1 ha2

private theorem nodeTrial_step_support {P : TreeSchedule} (c : NodeTrialCtx P) {r : ℕ}
    {frontier : Fin r} {x : Data r} {sz : Memory.State}
    (items : Fin c.rs.len → P.PrimId (c.j + 1)) (hinj : Function.Injective items)
    (hsrz : SeedEvalReady P c.w c.totalBits c.streamBase c.clmulBase c.scratchBase c.n_clmul sz)
    (hwfz : Memory.WellFormed c.w sz) (hrs_valz : RadixSortValid c.w c.rs sz)
    (hfrz : sz.frontier = x.regs frontier)
    (hlowz : ∀ a < x.regs frontier, a ∉ c.S_mem → sz.mem a = x.mem a)
    (hbitsz : ∀ off width, off < c.totalBits → width ≤ c.w →
      (off + width ≤ c.nodeBitOff ∨ c.nodeBitOff + P.nodeHashSeedBits (c.j + 1) ≤ off) →
      (c.j + 1 < P.depth → off + width ≤ c.cntBitOff ∨
        c.cntBitOff + 2 ^ P.branchBits (c.j + 1) * c.cntBits ≤ off) →
      readBitsAt c.streamBase off width c.w sz.mem = readBitsAt c.streamBase off width c.w x.mem)
    (hitems_x : ∀ i : Fin c.rs.len,
      readBitsAt c.streamBase (c.itemsBitOff + i.val * c.itemStride)
        (P.idBits (c.j + 1)) c.w x.mem = (items i).1.val ∧
      readBitsAt c.streamBase (c.itemsBitOff + i.val * c.itemStride + c.xRRelOff)
        c.xRBits c.w x.mem = (items i).2.val) :
    let sb : SampleBitEnv := { streamBase := c.streamBase, w := c.w, oneConst := 1 }
    let S_prim : Finset (P.PrimId (c.j + 1)) := Finset.univ.image items
    ∀ a s₁, (a, s₁) ∈ ((Memory.spec c.w).toRandomized.withCoins.run
        (sampleBitsLoopGenProg ((sb, c.nodeBitOff), P.nodeHashSeedBits (c.j + 1))) sz).support →
      CheckNodeSeedPre c.w c.env s₁ ∧
      (Memory.spec c.w).ValidHistory s₁
        ((Memory.spec c.w).clientHistory s₁ (checkNodeSeedGenProg c.env)) ∧
      memoryCost (checkNodeSeedGenProg c.env) s₁ ≤ nodeSeedTrialBudget c.env ∧
      (let s₂ := (Memory.spec 0).clientState s₁ (checkNodeSeedGenProg c.env)
       let res := (Memory.spec 0).clientResult s₁ (checkNodeSeedGenProg c.env)
       s₂.frontier = sz.frontier ∧
       SeedEvalReady P c.w c.totalBits c.streamBase c.clmulBase c.scratchBase c.n_clmul s₂ ∧
       (res = 0 ∨ res = 1) ∧
       (res = 1 ↔ P.IsGoodNodeSeed (c.j + 1)
         (extractNodeSeed P (c.j + 1) c.streamBase c.nodeBitOff c.n_clmul c.w s₂.mem) S_prim) ∧
       extractNodeSeed P (c.j + 1) c.streamBase c.nodeBitOff c.n_clmul c.w s₂.mem =
         extractNodeSeed P (c.j + 1) c.streamBase c.nodeBitOff c.n_clmul c.w s₁.mem ∧
       (∀ addr < x.regs frontier, addr ∉ c.S_mem → s₂.mem addr = x.mem addr) ∧
       (∀ off width, off < c.totalBits → width ≤ c.w →
         (off + width ≤ c.nodeBitOff ∨ c.nodeBitOff + P.nodeHashSeedBits (c.j + 1) ≤ off) →
         (c.j + 1 < P.depth → off + width ≤ c.cntBitOff ∨
           c.cntBitOff + 2 ^ P.branchBits (c.j + 1) * c.cntBits ≤ off) →
         readBitsAt c.streamBase off width c.w s₂.mem =
           readBitsAt c.streamBase off width c.w x.mem)) := by
  intro sb S_prim a s₁ hsup₁
  have hsb_sup := sampleBitsLoop_support (w := c.w) (env := sb) rfl
    (P.nodeHashSeedBits (c.j + 1)) c.nodeBitOff sz hwfz c.hseed_bd hsrz.hfr_st
  rw [sampleBitsLoopGenProg_apply] at hsup₁
  obtain ⟨_, hs1_fr, hs1_wf, hs1_out, hs1_bits⟩ := hsb_sup.2 a s₁ hsup₁
  have hs1_rdy :
      SeedEvalReady P c.w c.totalBits c.streamBase c.clmulBase c.scratchBase c.n_clmul s₁ :=
    hsrz.congr_outside hs1_fr.symm.le fun addr ha1 ha2 =>
      hs1_out addr (Set.disjoint_right.mp c.hdisj_st_cl ⟨ha1, ha2⟩)
  have hs1_bits_x : ∀ off width, off < c.totalBits → width ≤ c.w →
      (off + width ≤ c.nodeBitOff ∨ c.nodeBitOff + P.nodeHashSeedBits (c.j + 1) ≤ off) →
      (c.j + 1 < P.depth → off + width ≤ c.cntBitOff ∨
        c.cntBitOff + 2 ^ P.branchBits (c.j + 1) * c.cntBits ≤ off) →
      readBitsAt c.streamBase off width c.w s₁.mem = readBitsAt c.streamBase off width c.w x.mem :=
    fun off width hlt hkw hob_s hob_c => (readBitsAt_congr_single_bits hkw fun k hk =>
      hs1_bits (off + k) (by rcases hob_s with h | h <;> [left; right] <;> omega)).trans
      (hbitsz off width hlt hkw hob_s hob_c)
  have hitems_s1 := nodeTrial_items_at c hs1_rdy hs1_bits_x items hitems_x
  obtain ⟨hc_pre, hc_ft⟩ := checkNodeSeed_spec
    (nodeTrial_mkValid c hs1_rdy (hrs_valz.of_frontier hs1_fr) items hitems_s1) hs1_wf items hinj
    hitems_s1
  have hc_mc : memoryCost (checkNodeSeedGenProg c.env) s₁ ≤ nodeSeedTrialBudget c.env :=
    (nodeSeedTrialBudget_eq (env := c.env) rfl rfl c.hrp fun hlt =>
      show (if c.j + 1 < P.depth then 2 ^ P.branchBits (c.j + 1) else 0) = _ from
        ite_eq_left hlt).symm ▸
      (memoryCost_eq_totalCost c.w (checkNodeSeedGenProg c.env) s₁ ▸ hc_ft.cost_le)
  have hc_mod := hc_ft.modifies
  have hc_post := hc_ft.post
  rw [clientState_width c.w] at hc_mod hc_post
  rw [clientResult_width c.w] at hc_post
  obtain ⟨hc_fr, -, hc_rdy, hc_01, hc_iff, hc_bits⟩ := hc_post
  have hc_bits' : c.j + 1 < P.depth → ∀ off width, off < c.totalBits →
      (off + width ≤ c.cntBitOff ∨ c.cntBitOff + 2 ^ P.branchBits (c.j + 1) * c.cntBits ≤ off) →
      readBitsAt c.streamBase off width c.w
        ((Memory.spec 0).clientState s₁ (checkNodeSeedGenProg c.env)).mem =
      readBitsAt c.streamBase off width c.w s₁.mem :=
    fun hlt off width hoff hdis => hc_bits hlt off width hoff
      (show off + width ≤ c.cntBitOff ∨ c.cntBitOff +
          (if c.j + 1 < P.depth then 2 ^ P.branchBits (c.j + 1) else 0) * c.cntBits ≤ off from
        (ite_eq_left hlt).symm ▸ hdis)
  have hseed_same := nodeTrial_seed_same c hs1_rdy hc_mod hc_bits'
  refine ⟨hc_pre, hc_ft.validHistory, hc_mc, hc_fr.trans hs1_fr, hc_rdy, hc_01,
    hseed_same ▸ hc_iff, hseed_same, fun addr hlt hna =>
      (hc_mod.mem_eq_of_not_mem (hs1_fr.symm ▸ hfrz.symm ▸ hlt)
        (nodeTrial_mem_chk_sub c hna)).trans
        ((hs1_out addr fun hst => hna (Or.inl (Or.inr hst))).trans (hlowz addr hlt hna)),
    fun off width hoff hkw hob_s hob_c => ?_⟩
  by_cases hlt : c.j + 1 < P.depth
  · exact (hc_bits' hlt off width hoff (hob_c hlt)).trans
      (hs1_bits_x off width hoff hkw hob_s hob_c)
  · exact (readBitsAt_congr (Nat.zero_lt_of_lt hsrz.h2bTri_lt) hoff fun addr ha1 ha2 =>
      nodeTrial_leaf_stream_eq c hlt hs1_rdy hc_mod ha1 ha2).trans
      (hs1_bits_x off width hoff hkw hob_s hob_c)

/-- Width-free (`¬ReadsWidth`) randomized `Code .standard` rejection sampler at non-root levels
`1 ≤ j + 1 ≤ depth`: assuming `P.ConcentrationReady` (proved for `canonicalSchedule`) and the
stated layout and readiness premises, draws a good node seed `g : P.NodeSeed (j + 1)` uniformly
from `goodNodeSeeds P (j + 1) S_prim` in expected time
`O(nodeHashSeedBits (j + 1) + checkNodeSeedCost P (j + 1) n_clmul env)`. -/
theorem exists_sampleNodeSeed_code :
    ∃ n C : ℕ,
      ∃ emit : ∀ {r : ℕ}, (frontier oneReg : Fin r) →
          (Fin (WordEncoding.width NodeSeedTrialInput) → Fin r) →
          (Fin (1 + n + 1) → Fin r) → Code .standard r,
        ∀ {r : ℕ} (frontier oneReg : Fin r)
          (src : Fin (WordEncoding.width NodeSeedTrialInput) → Fin r)
          (tmp : Fin (1 + n + 1) → Fin r),
          Function.Injective tmp →
          (∀ i j', src i ≠ tmp j') →
          (∀ j', tmp j' ≠ frontier) →
          (∀ i, src i ≠ frontier) →
          oneReg ≠ frontier →
          (∀ i, src i ≠ oneReg) →
          (∀ j', tmp j' ≠ oneReg) →
          ¬ (emit frontier oneReg src tmp).ReadsWidth ∧
          ∀ {P : TreeSchedule}, P.ConcentrationReady →
            ∀ {w totalBits streamBase nodeBitOff clmulBase scratchBase n_clmul
              itemsBitOff itemStride xRRelOff xRBits cntBitOff cntBits len j : ℕ}
            {rs : RadixSortEnv} {rp : RouterEvalParams},
            j + 1 ≤ P.depth →
            Disjoint (Set.Ico streamBase (streamBase + packedWords totalBits 1 w))
              (Set.Ico clmulBase (clmulBase + packedWords (2 ^ (2 * clmulChunkBits n_clmul))
                (2 * clmulChunkBits n_clmul) w)) →
            nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ totalBits →
            xRBits ≤ w →
            P.idBits (j + 1) ≤ itemStride →
            xRRelOff + xRBits ≤ itemStride →
            itemsBitOff + len * itemStride < totalBits →
            (nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ itemsBitOff ∨
              itemsBitOff + len * itemStride ≤ nodeBitOff) →
            rs.len = len →
            rs.keyBits = P.idBits (j + 1) →
            rs.keyBits ≤ 4 * rs.radBits →
            Disjoint rs.workReg (Set.Ico clmulBase (clmulBase + packedWords
              (2 ^ (2 * clmulChunkBits n_clmul)) (2 * clmulChunkBits n_clmul) w)) →
            Disjoint rs.workReg (Set.Ico streamBase (streamBase + packedWords totalBits 1 w)) →
            Disjoint rs.keysReg (triScratchSet w (mkIdTriParams P (j + 1) w streamBase nodeBitOff
              clmulBase scratchBase n_clmul)) →
            (j + 1 < P.depth → rp = mkRouterEvalParams P (j + 1) w streamBase
              (nodeBitOff + FeistelPerm.idCompressorSeedBits (P.idBits (j + 1))
                (P.idCompRightUniv (j + 1))) clmulBase scratchBase n_clmul) →
            (j + 1 < P.depth → cntBits ≤ w) →
            (j + 1 < P.depth → cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ totalBits) →
            (j + 1 < P.depth →
              (nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ cntBitOff ∨
                cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ nodeBitOff)) →
            (j + 1 < P.depth →
              (itemsBitOff + len * itemStride ≤ cntBitOff ∨
                cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ itemsBitOff)) →
            (j + 1 < P.depth → len < 2 ^ cntBits) →
            P.nLow (j + 1) ≤ len → len ≤ P.nHigh (j + 1) →
            ∀ (items : Fin len → P.PrimId (j + 1)), Function.Injective items →
            ∀ (x : Data r), x.Bounded w →
            let s₀ := memoryState frontier x
            let cnt : BucketCntEnv :=
              { w := w, streamBase := streamBase, cntBitOff := cntBitOff, cntBits := cntBits,
                numBuckets := if j + 1 < P.depth then 2 ^ P.branchBits (j + 1) else 0 }
            let env : NodeSeedCheckEnv :=
              { tp := mkIdTriParams P (j + 1) w streamBase nodeBitOff clmulBase scratchBase n_clmul
                rs := rs
                rp := rp
                cnt := cnt
                w := w, streamBase := streamBase, isInner := if j + 1 < P.depth then 1 else 0,
                itemsBitOff := itemsBitOff, itemStride := itemStride, xRRelOff := xRRelOff,
                xLBits := P.idBits (j + 1), xRBits := xRBits,
                branchBits := if j + 1 < P.depth then P.branchBits (j + 1) else 0,
                maskBranch := if j + 1 < P.depth then 2 ^ P.branchBits (j + 1) - 1 else 0,
                nLowNext := if j + 1 < P.depth then P.nLow (j + 2) else 0,
                nHighNext := if j + 1 < P.depth then P.nHigh (j + 2) else 0 }
            let S_mem : Set ℕ :=
              triScratchSet w env.tp ∪ rs.workReg ∪
                Set.Ico streamBase (streamBase + packedWords totalBits 1 w) ∪
                if j + 1 < P.depth then routerScratchSet w env.rp else ∅
            let sb : SampleBitEnv := { w := w, streamBase := streamBase, oneConst := 1 }
            let budget := checkNodeSeedCost P (j + 1) n_clmul env
            let d : NodeSeedTrialInput :=
              { env := env, sb := sb, seedBitOff := nodeBitOff,
                seedBits := P.nodeHashSeedBits (j + 1) }
            let S_prim : Finset (P.PrimId (j + 1)) := Finset.univ.image items
            RadixSortValid w rs s₀ →
            (x.regs ∘ src = WordEncoding.encode d) →
            SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul s₀ →
            (∀ i : Fin len,
              readBitsAt streamBase (itemsBitOff + i.val * itemStride) (P.idBits (j + 1)) w x.mem =
                (items i).1.val ∧
              readBitsAt streamBase (itemsBitOff + i.val * itemStride + xRRelOff) xRBits w x.mem =
                (items i).2.val) →
            ∃ hE : (goodNodeSeeds P (j + 1) S_prim).Nonempty,
            ∃ μ : PMF (Data r),
              ExecCodeDist w (emit frontier oneReg src tmp) x μ
                ((2 * (C * (P.nodeHashSeedBits (j + 1) * 7 + budget + 1 + 1)) + 8 : ℕ) : ℝ≥0∞) ∧
              μ.map (fun y =>
                extractNodeSeed P (j + 1) streamBase nodeBitOff n_clmul w y.mem) =
                PMF.uniformOfFinset (goodNodeSeeds P (j + 1) S_prim) hE ∧
              ∀ y ∈ μ.support,
                y.Bounded w ∧
                y.regs frontier = x.regs frontier ∧
                (∀ i, i ≠ frontier → i ≠ oneReg → (∀ j', tmp j' ≠ i) →
                  y.regs i = x.regs i) ∧
                SeedEvalReady P w totalBits streamBase clmulBase scratchBase n_clmul
                  (memoryState frontier y) ∧
                P.IsGoodNodeSeed (j + 1)
                  (extractNodeSeed P (j + 1) streamBase nodeBitOff n_clmul w y.mem) S_prim ∧
                (∀ addr < x.regs frontier, addr ∉ S_mem → y.mem addr = x.mem addr) ∧
                (∀ off width, off < totalBits → width ≤ w →
                  (off + width ≤ nodeBitOff ∨
                    nodeBitOff + P.nodeHashSeedBits (j + 1) ≤ off) →
                  (j + 1 < P.depth → off + width ≤ cntBitOff ∨
                    cntBitOff + 2 ^ P.branchBits (j + 1) * cntBits ≤ off) →
                  readBitsAt streamBase off width w y.mem =
                    readBitsAt streamBase off width w x.mem) := by
  classical
  obtain ⟨n, C, emitT, hT⟩ := realizesRand_trialNodeSeed
  refine ⟨n, C, fun frontier oneReg src tmp => rejectionLoopCode (tmp (Fin.castAdd (n + 1) 0))
    oneReg ((emitT frontier src tmp).mapSimulates .exactStandard), ?_⟩
  intro r frontier oneReg src tmp htmp hdisj htf hsf hof hso hto
  obtain ⟨hnw, hrun⟩ := hT frontier src tmp htmp hdisj htf hsf
  refine ⟨rejectionLoopCode_not_readsWidth fun h =>
    hnw (Code.readsWidth_of_mapSimulates .exactStandard h), ?_⟩
  intro P hcr w totalBits streamBase nodeBitOff clmulBase scratchBase n_clmul
    itemsBitOff itemStride xRRelOff xRBits cntBitOff cntBits len j rs rp
    hℓ hdisj_st_cl hseed_bd hxr_w hxl_le hxr_le hitems_bd hdisj_seed_it
    hrs_len hrs_kb hrs_cov hdisj_cl_rs hdisj_st_rs hdisj_tri_rs hrp
    hcbw hcnt_bd hdisj_seed_cnt hdisj_items_cnt hlen_cb hlo hhi items hinj x hx_b
    s₀ cnt env S_mem sb budget d S_prim hrs_val hin hsr₀ hitems_x
  subst hrs_len
  have hcb1 : j + 1 < P.depth → 1 ≤ cntBits := fun hlt => Nat.pos_of_ne_zero
    (Nat.one_lt_two_pow_iff.mp (lt_of_le_of_lt (le_trans (P.nLow_pos hℓ) hlo) (hlen_cb hlt)))
  have hcard_S : #S_prim = rs.len := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let ctx : NodeTrialCtx P :=
    ⟨w, totalBits, streamBase, nodeBitOff, clmulBase, scratchBase, n_clmul, itemsBitOff,
      itemStride, xRRelOff, xRBits, cntBitOff, cntBits, j, rs, rp, hℓ, hdisj_st_cl, hseed_bd,
      hxr_w, hxl_le, hxr_le, hitems_bd, hdisj_seed_it, hrs_kb, hrs_cov, hdisj_cl_rs, hdisj_st_rs,
      hdisj_tri_rs, hrp, hcb1, hcbw, hcnt_bd, hdisj_seed_cnt, hdisj_items_cnt, hlen_cb⟩
  have hcl_le_w : clmulChunkBits n_clmul ≤ w :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans_lt hsr₀.h2bTri_lt |>.le
  have hbud_eq : nodeSeedTrialBudget env = budget :=
    nodeSeedTrialBudget_eq rfl rfl hrp fun hlt => ite_eq_left hlt
  obtain ⟨hE, μ, hex_loop, hlaw_loop, hsup_loop⟩ := seedSample_rejectionLoop
    (TrialPre := TrialNodeSeedPre) (CheckPre := CheckNodeSeedPre) hcr hℓ
    emitT frontier oneReg src tmp hdisj (htf _) hof hso hto d env x hx_b hin rfl
    (fun _ h1 h2 => ⟨h1, fun a s₁ hs => ⟨(h2 a s₁ hs).1, hbud_eq.symm ▸ (h2 a s₁ hs).2⟩⟩)
    (fun x' hxb hin' hpre' hdv => by
      have hlaw := hrun w d x' hxb hin' hpre' hdv
      dsimp only [d] at hlaw
      rwa [hbud_eq] at hlaw)
    hseed_bd (hsr₀.hfit_tb.of_le hseed_bd) hsr₀.hfr_st
    (fun _ => (effChunkBits_le_clmulChunkBits _ _).trans hcl_le_w)
    (fun h0 _ => absurd h0 (Nat.succ_ne_zero j))
    (fun hlt _ => (hsr₀.branchBits_lt hlt).le)
    S_prim (hcard_S ▸ hlo) (hcard_S ▸ hhi) (ctx.MemInv frontier x)
    ⟨hsr₀, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩
    (fun sz hwfz ⟨hsrz, hlowz, hbitsz⟩ hfrz a s₁ hs₁ => by
      obtain ⟨hp, hv, hm, hs2_fr, hs2_rdy, hs2_01, hs2_iff, hs2_same, hs2_low, hs2_bits⟩ :=
        nodeTrial_step_support ctx items hinj hsrz hwfz (hrs_val.of_frontier hfrz) hfrz hlowz
          hbitsz hitems_x a s₁ hs₁
      exact ⟨hp, hv, hbud_eq.symm ▸ hm, hs2_fr.trans hfrz, ⟨hs2_rdy, hs2_low, hs2_bits⟩, hs2_01,
        hs2_iff, hs2_same⟩)
  exact ⟨hE, μ, hex_loop, hlaw_loop, fun y hy => by
    obtain ⟨hyb, hfr_y, hreg_y, ⟨hrdy_y, hlow_y, hbits_y⟩, hg_y⟩ := hsup_loop y hy
    exact ⟨hyb, hfr_y, hreg_y, hrdy_y, hg_y, hlow_y, hbits_y⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSample
end
