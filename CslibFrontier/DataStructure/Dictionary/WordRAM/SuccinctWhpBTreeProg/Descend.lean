/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpBTreeProg.Layout
import CslibFrontier.Tactic.Realize

/-!
# Layout-Parameterized Read-Only Root-to-Leaf B+-Tree Descent (`descendLoopLayoutProg`)

Implements and certifies the bounded `iterate` read-only root-to-leaf descent subroutines
`descendLoopLayoutProg` and `descendLoopGenProg` over `Basis.exact` with `RealizesBounded` /
`Realizes`, `Memory.RWConfined`, and `ValidProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Finset
open scoped BigOperators
open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.WordEncoding (encode)
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-- Precondition for one read-only layout descent step `d = ((r, q), cur)`. -/
private def DescendStepLayoutPre (w : ℕ)
    (d : (BTreeSliceRef × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((r, q), cur) := d
  ∃ B sl isRoot lo hi mf T,
    r.Valid B w ∧
    r.MemRep B.nSlice sl s.mem ∧
    T.rootIdx = cur ∧
    lo ≤ q ∧ q ≤ hi ∧ hi < 2 ^ r.fpBits ∧
    ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T

/-- Single step of `descendToLeaf` (`d = ((r, q), cur)`). -/
private def descendStepLayoutProg : (BTreeSliceRef × ℕ) × ℕ → Memory.Prog ℕ
  | ((r, q), cur) => do
    let nd ← readBTreeNodeLayoutProg (r, cur)
    let isLf ← pure (nd.metaWord % 2)
    let z1 ← pure 1
    if isLf = z1 then
      pure cur
    else do
      let cnt ← pure (nd.metaWord / 2)
      let rank ← swarRankScalarProg ((r.fpBits, r.tMin), ((cnt, q), nd.keysWord))
      laneGetGenProg ((r.wValLane, nd.valsWord), rank)

private theorem rwConfined_descendStepLayout {r : BTreeSliceRef} {B : BTreePoolBounds}
    {q cur : ℕ} {s : Memory.State} (hw : 0 < r.w) (hcur : cur < B.nSlice)
    (hnr : r.nodeBase + B.nSlice ≤ B.totalNodes) :
    Memory.RWConfined (r.nodeOwnedSet B) ∅ s (descendStepLayoutProg ((r, q), cur)) := by
  unfold descendStepLayoutProg
  refine Memory.RWConfined.bind_same (rwConfined_readBTreeNodeLayout hw hcur hnr) ?_
  rw [Memory.RWConfined.clientState_eq_of_empty (rwConfined_readBTreeNodeLayout hw hcur hnr)]
  simp only [pure_bind]
  refine Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _) (fun _ => ?_)
  refine Memory.RWConfined.bind_same (rwConfined_swarRankScalarProg _ _ _ _) ?_
  exact rwConfined_laneGetGenProg _ _ _ _

private theorem memoryCost_descendStepLayout (d : (BTreeSliceRef × ℕ) × ℕ)
    (s : Memory.State) : memoryCost (descendStepLayoutProg d) s = 6 := by
  rcases d with ⟨⟨r, q⟩, cur⟩
  unfold descendStepLayoutProg
  rw [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_readBTreeNodeLayout]
  simp only [pure_bind]
  split_ifs
  · simp
  · simp [← PFunctor.FreeM.bind_eq_bind, memoryCost_bind, memoryCost_swarRankScalarProg,
      memoryCost_laneGetGenProg]

private theorem realizesBounded_descendStepLayout :
    RealizesBounded .exact descendStepLayoutProg
      (encode (α := (BTreeSliceRef × ℕ) × ℕ)) (encode (α := ℕ))
      DescendStepLayoutPre (fun _ _ => 0) := by
  unfold descendStepLayoutProg
  realize [realizesBounded_readBTreeNodeLayout, realizesBounded_swarRankScalar,
    realizesBounded_laneGetGen] cases ⟨⟨r, q⟩, cur⟩
  all_goals
    obtain ⟨B, sl, isRoot, lo, hi, mf, T, hval, hrep, hrt, hqlo, hqhi, hhi, hv⟩ := h
    rcases hval.hwEq with rfl
    obtain ⟨hcur_lt, hcnt_le, _, hkw_cnt, _, _, hlanes⟩ :=
      validSubtree_root_bounds_gen (Nat.le_of_succ_le hval.two_le_tMin) hval.hmetaCap hhi hv
    rw [hrt] at hcur_lt hcnt_le hkw_cnt hlanes
    try simp only [clientState_readBTreeNodeLayout (r, cur) s,
      clientResult_readBTreeNodeLayout hcur_lt hrep] at *
    first
    | exact hval.two_le_tMin
    | exact hval.one_lt_pow_w
    | exact hval.two_lt_pow_w
    | exact ⟨B, hval, hcur_lt.trans_le hrep.1⟩
    | exact hval.h4key
    | exact hcnt_le.trans_lt (by have := hval.htMin; omega)
    | exact hqhi.trans_lt hhi
    | exact hkw_cnt
    | exact hlanes
    | exact hval.wValLane_lt
    | (rw [clientResult_swarRankScalarProg]
       exact hval.fits_rank_mul_val)

/-- Bounded `iterate` loop refining `descendToLeaf` (`d = (((r, q), cur), fuel)`). -/
def descendLoopLayoutProg : ((BTreeSliceRef × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | ((d0, cur), fuel) => iterate descendStepLayoutProg d0 fuel cur

/-- `descendLoopLayoutProg` incurs `6 * fuel` memory operations unconditionally. -/
@[simp, scoped grind =]
theorem memoryCost_descendLoopLayout (d : ((BTreeSliceRef × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    memoryCost (descendLoopLayoutProg d) s = 6 * d.2 := by
  rcases d with ⟨⟨d0, cur⟩, fuel⟩
  exact memoryCost_iterate_eq_of descendStepLayoutProg 6 d0
    (fun a t => memoryCost_descendStepLayout (d0, a) t) fuel cur s

/-- Precondition for `descendLoopLayoutProg` (`d = (((r, q), cur), fuel)`). -/
def DescendLoopLayoutPre (w : ℕ) :
    ((BTreeSliceRef × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | ((d0, cur), fuel), s =>
    iterationSafe descendStepLayoutProg DescendStepLayoutPre w d0 fuel cur s

/-- Zero-fuel base case for `DescendLoopLayoutPre`. -/
@[simp] theorem descendLoopLayoutPre_zero (w : ℕ) (d0 : BTreeSliceRef × ℕ) (cur : ℕ)
    (s : Memory.State) :
    DescendLoopLayoutPre w ((d0, cur), 0) s :=
  trivial

/-- Step-1 elimination for `DescendLoopLayoutPre`: positive fuel `fuel + 1` requires the initial
read-only descent subtree invariants at `((r, q), cur)`. -/
theorem descendLoopLayoutPre_succ_exists {w q cur fuel : ℕ} {r : BTreeSliceRef}
    {s : Memory.State} (h : DescendLoopLayoutPre w (((r, q), cur), fuel + 1) s) :
    ∃ B sl isRoot lo hi mf T,
      r.Valid B w ∧
      r.MemRep B.nSlice sl s.mem ∧
      T.rootIdx = cur ∧
      lo ≤ q ∧ q ≤ hi ∧ hi < 2 ^ r.fpBits ∧
      ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T :=
  h.1

theorem realizesBounded_descendLoopLayout :
    RealizesBounded .exact descendLoopLayoutProg
      (encode (α := ((BTreeSliceRef × ℕ) × ℕ) × ℕ)) (encode (α := ℕ))
      DescendLoopLayoutPre (fun _ _ => 0) := by
  unfold descendLoopLayoutProg DescendLoopLayoutPre
  exact RealizesBounded.iterate₀ (encode (α := BTreeSliceRef × ℕ)) (encode (α := ℕ))
    realizesBounded_descendStepLayout fun d s => (memoryCost_descendStepLayout d s).symm ▸ by decide

private theorem descendStepLayout_leaf {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur c0 lo hi : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf
      (.leaf cur c0)) :
    (Memory.spec 0).clientState s (descendStepLayoutProg ((r, q), cur)) = s ∧
    (Memory.spec 0).clientResult s (descendStepLayoutProg ((r, q), cur)) = cur ∧
    memoryCost (descendStepLayoutProg ((r, q), cur)) s = 6 ∧
    Memory.RWConfined (r.nodeOwnedSet B) ∅ s (descendStepLayoutProg ((r, q), cur)) := by
  have hcur_lt : cur < sl.alloc := hT.1
  have hmod1 : (sl.nodes cur).metaWord % 2 = 1 := by
    simp [hT.2.1, mkNodeMeta, Nat.add_mul_mod_self_left]
  have hst := clientState_readBTreeNodeLayout (r, cur) s
  have hres := clientResult_readBTreeNodeLayout hcur_lt hrep
  have hrw := rwConfined_descendStepLayout (q := q) (s := s) hv.w_pos
    (hcur_lt.trans_le hrep.1) hv.hnodeRange
  refine ⟨hrw.clientState_eq_of_empty, ?_, memoryCost_descendStepLayout _ _, hrw⟩
  simp [descendStepLayoutProg, clientResult_bind, hst, hres, hmod1,
    StateTransitionSpec.clientResult_pure]

private theorem descendStepLayout_branch {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur c0 lo hi : ℕ}
    {cs : Fin (c0 + 1) → BTreeTree} {sl : BTreeSlice} {mf : ℕ → Option ℕ} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf
      (.branch cur c0 cs))
    (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ r.fpBits) :
    let rk := swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord
    ∃ hr_le : rk ≤ c0,
      let r_fin : Fin (c0 + 1) := ⟨rk, Nat.lt_succ_of_le hr_le⟩
      (Memory.spec 0).clientState s (descendStepLayoutProg ((r, q), cur)) = s ∧
      (Memory.spec 0).clientResult s (descendStepLayoutProg ((r, q), cur)) = (cs r_fin).rootIdx ∧
      memoryCost (descendStepLayoutProg ((r, q), cur)) s = 6 ∧
      Memory.RWConfined (r.nodeOwnedSet B) ∅ s (descendStepLayoutProg ((r, q), cur)) := by
  obtain ⟨hr_le, _, _, _⟩ := branch_child_routing hv.two_le_tMin hv.hkeyCap hT hhi hqlo hqhi
  refine ⟨hr_le, ?_⟩
  let r_fin : Fin (c0 + 1) := ⟨swarRank r.fpBits (2 * r.tMin) c0 q (sl.nodes cur).keysWord,
    Nat.lt_succ_of_le hr_le⟩
  obtain ⟨hcur_lt, hmeta, _, _, _, _, _, _, _, _, _, _, hcs⟩ := hT
  have hmod0 : (sl.nodes cur).metaWord % 2 ≠ 1 := by simp [hmeta, mkNodeMeta]
  have hcnt : (sl.nodes cur).metaWord / 2 = c0 := hmeta ▸ metaCount_mkNodeMeta false c0
  have hst := clientState_readBTreeNodeLayout (r, cur) s
  have hres := clientResult_readBTreeNodeLayout hcur_lt hrep
  have hrw := rwConfined_descendStepLayout (q := q) (s := s) hv.w_pos
    (hcur_lt.trans_le hrep.1) hv.hnodeRange
  refine ⟨hrw.clientState_eq_of_empty, ?_, memoryCost_descendStepLayout _ _, hrw⟩
  simp only [descendStepLayoutProg, clientResult_bind, hst, hres, pure_bind, hmod0, ↓reduceIte,
    hcnt, clientResult_swarRankScalarProg, clientResult_laneGetGenProg]
  exact (hcs r_fin).1

private theorem descendStepLayout_exists {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur f lo hi : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hrt : T.rootIdx = cur) (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ r.fpBits)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T) :
    ∃ (isRoot' : Bool) (cur' lo' hi' : ℕ) (T' : BTreeTree),
      (Memory.spec 0).clientState s (descendStepLayoutProg ((r, q), cur)) = s ∧
      (Memory.spec 0).clientResult s (descendStepLayoutProg ((r, q), cur)) = cur' ∧
      memoryCost (descendStepLayoutProg ((r, q), cur)) s = 6 ∧
      Memory.RWConfined (r.nodeOwnedSet B) ∅ s (descendStepLayoutProg ((r, q), cur)) ∧
      descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes (f + 1) cur q =
        descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes f cur' q ∧
      T'.rootIdx = cur' ∧ lo' ≤ q ∧ q ≤ hi' ∧ hi' < 2 ^ r.fpBits ∧
      ValidSubtree isRoot' r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo' hi' mf T' := by
  cases T with
  | leaf idx c0 =>
    obtain rfl : cur = idx := hrt.symm
    obtain ⟨hst, hres, hmc, hrw⟩ := descendStepLayout_leaf (q := q) hv hrep hT
    exact ⟨isRoot, cur, lo, hi, .leaf cur c0, hst, hres, hmc, hrw,
      by cases f <;> simp [descendToLeaf, hT.2.1], rfl, hqlo, hqhi, hhi, hT⟩
  | branch idx c0 cs =>
    obtain rfl : cur = idx := hrt.symm
    obtain ⟨hr_le, hclo_q, hq_chi, _⟩ :=
      branch_child_routing hv.two_le_tMin hv.hkeyCap hT hhi hqlo hqhi
    obtain ⟨hr_le', hst, hres, hmc, hrw⟩ :=
      descendStepLayout_branch (q := q) hv hrep hT hqlo hqhi hhi
    let r_fin : Fin (c0 + 1) := ⟨_, Nat.lt_succ_of_le hr_le'⟩
    have hchi_le : childHi (r.fpBits + 2) hi c0 (sl.nodes cur).keysWord r_fin.val ≤ hi :=
      childHi_le hT.2.2.2.2.2.2.2.1.le hT.2.2.2.2.2.2.2.2.1
    refine ⟨false, (cs r_fin).rootIdx, _, _, cs r_fin, hst, hres, hmc, hrw, ?_,
      rfl, hclo_q, hq_chi, hchi_le.trans_lt hhi, (hT.2.2.2.2.2.2.2.2.2.2.2.2 r_fin).2⟩
    simp [descendToLeaf, hT.2.1, (hT.2.2.2.2.2.2.2.2.2.2.2.2 r_fin).1, r_fin]

theorem descendLoopLayoutProg_spec {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur fuel lo hi : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hrt : T.rootIdx = cur) (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ r.fpBits)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T) :
    let prog := descendLoopLayoutProg (((r, q), cur), fuel)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      descendToLeaf r.fpBits r.wValLane r.tMin sl.nodes fuel cur q ∧
    memoryCost prog s = 6 * fuel ∧
    Memory.RWConfined (r.nodeOwnedSet B) ∅ s prog ∧
    DescendLoopLayoutPre w (((r, q), cur), fuel) s := by
  unfold DescendLoopLayoutPre
  induction fuel generalizing isRoot cur lo hi T with
  | zero => exact ⟨rfl, rfl, rfl, Memory.RWConfined.pure _, trivial⟩
  | succ f ih =>
    have hsafe1 : DescendStepLayoutPre w ((r, q), cur) s :=
      ⟨B, sl, isRoot, lo, hi, mf, T, hv, hrep, hrt, hqlo, hqhi, hhi, hT⟩
    obtain ⟨isRoot', cur', lo', hi', T', hst, hres, _, hrw, hdesc, hrt', hlo', hhi',
      hhi_lt', hT'⟩ := descendStepLayout_exists (f := f) hv hrep hrt hqlo hqhi hhi hT
    obtain ⟨ih_st, ih_res, _, ih_rw, ih_safe⟩ := ih hrt' hlo' hhi' hhi_lt' hT'
    refine ⟨?_, ?_, memoryCost_descendLoopLayout _ _, ?_, hsafe1, ?_⟩
    · dsimp only [descendLoopLayoutProg, iterate] at ih_st ⊢
      rwa [clientState_bind, hst, hres]
    · dsimp only [descendLoopLayoutProg, iterate] at ih_res ⊢
      rwa [clientResult_bind, hst, hres, hdesc]
    · dsimp only [descendLoopLayoutProg, iterate] at ih_rw ⊢
      exact Memory.RWConfined.bind_same hrw (by simpa only [hst, hres] using ih_rw)
    · simpa only [hst, hres] using ih_safe

/-- Sufficient introduction rule for `DescendLoopLayoutPre` at arbitrary fuel `fuel` from
valid subtree invariants. -/
theorem descendLoopLayoutPre_of_validSubtree {isRoot : Bool}
    {r : BTreeSliceRef} {B : BTreePoolBounds} {w q cur fuel lo hi : ℕ}
    {sl : BTreeSlice} {mf : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (hv : r.Valid B w) (hrep : r.MemRep B.nSlice sl s.mem)
    (hrt : T.rootIdx = cur) (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ r.fpBits)
    (hT : ValidSubtree isRoot r.fpBits r.wValLane r.tMin sl.alloc sl.nodes lo hi mf T) :
    DescendLoopLayoutPre w (((r, q), cur), fuel) s :=
  (descendLoopLayoutProg_spec hv hrep hrt hqlo hqhi hhi hT).2.2.2.2

/-- Bounded `iterate` loop refining `descendToLeaf`
(`d = (((((cp, base), sIdx), q), cur), fuel)`). -/
@[irreducible] def descendLoopGenProg :
    ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((((cp, base), sIdx), q), cur), fuel) => do
    let r ← whpBTreeSliceRefProg ((cp, base), sIdx)
    descendLoopLayoutProg (((r, q), cur), fuel)

/-- Precondition for `descendLoopGenProg` (`d = (((((cp, base), sIdx), q), cur), fuel)`). -/
@[expose] def DescendLoopGenPre (w : ℕ) :
    ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ) × ℕ → Memory.State → Prop
  | (((((cp, base), sIdx), q), cur), fuel), s =>
    WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp ∧
      DescendLoopLayoutPre w (((whpBTreeSliceRef cp base sIdx, q), cur), fuel) s

/-- Characterization of `DescendLoopGenPre`. -/
theorem descendLoopGenPre_iff {w : ℕ} {cp : WhpCoreParams} {base sIdx q cur fuel : ℕ}
    {s : Memory.State} :
    DescendLoopGenPre w (((((cp, base), sIdx), q), cur), fuel) s ↔
      WhpLargeEnvGen w cp base ∧ sIdx < 3 * wpM cp ∧
        DescendLoopLayoutPre w (((whpBTreeSliceRef cp base sIdx, q), cur), fuel) s :=
  Iff.rfl

private theorem realizesBounded_descendLoopGen :
    RealizesBounded .exact descendLoopGenProg
      (encode (α := ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ) × ℕ)) (encode (α := ℕ))
      DescendLoopGenPre (fun _ _ => 0) := by
  unfold descendLoopGenProg
  realize [realizesBounded_whpBTreeSliceRef, realizesBounded_descendLoopLayout]
    cases ⟨⟨⟨⟨⟨cp, base⟩, sIdx⟩, q⟩, cur⟩, fuel⟩
  rw [clientState_whpBTreeSliceRefProg, clientResult_whpBTreeSliceRefProg]
  exact h.2.2

theorem realizes_descendLoopGen :
    Realizes .exact descendLoopGenProg
      (WordEncoding.encode (α := ((((WhpCoreParams × ℕ) × ℕ) × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      DescendLoopGenPre
      (fun _ _ => 0) :=
  realizesBounded_descendLoopGen.toRealizes

theorem descendLoopGenProg_spec {isRoot : Bool}
    {c U V w n_max base sIdx q cur fuel lo hi : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ} {T : BTreeTree} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hsIdx : sIdx < 3 * numBucketsWhp n_max)
    (hrep : BTreeSliceMemRep base c U V w n_max sIdx sl s.mem)
    (hrt : T.rootIdx = cur) (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hhi : hi < 2 ^ fpBitsWhp n_max)
    (hv : ValidSubtree isRoot (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
      sl.alloc sl.nodes lo hi mapFn T) :
    let d0 := (((mkWhpCoreParams c U V w n_max, base), sIdx), q)
    let prog := descendLoopGenProg ((d0, cur), fuel)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      descendToLeaf (fpBitsWhp n_max) (valLaneBitsWhp n_max) (tMinWhp n_max)
        sl.nodes fuel cur q ∧
    memoryCost prog s = 6 * fuel ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog ∧
    DescendLoopGenPre w ((d0, cur), fuel) s := by
  have hth := henv.2.2.2.1
  have hr_val := valid_whpBTreeSliceRef henv hsIdx
  obtain ⟨hst, hres, hmc, hrw, hpre⟩ := descendLoopLayoutProg_spec hr_val
    ((whpBTreeSliceRef_memRep_iff hth).mp hrep) hrt hqlo hqhi
    (by rwa [whpBTreeSliceRef_fpBits hth])
    (by simpa only [whpBTreeSliceRef_fpBits hth, whpBTreeSliceRef_wValLane hth,
      whpBTreeSliceRef_tMin hth] using hv) (fuel := fuel)
  unfold descendLoopGenProg
  dsimp only
  rw [whpBTreeSliceRefProg_eq_pure, pure_bind]
  exact ⟨hst, by simpa only [whpBTreeSliceRef_fpBits hth, whpBTreeSliceRef_wValLane hth,
      whpBTreeSliceRef_tMin hth] using hres, hmc, fun ⟨_, hf⟩ =>
    Memory.rwConfined_readOnly_validHistory (hrw.mono Set.subset_union_right Set.Subset.rfl)
      (hr_val.ownedSet_lt_frontier ((whp_endAddr_le hth).trans hf)),
    ⟨⟨c, U, V, w, n_max, henv, rfl⟩, by rwa [wp_large_M hth], hpre⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
