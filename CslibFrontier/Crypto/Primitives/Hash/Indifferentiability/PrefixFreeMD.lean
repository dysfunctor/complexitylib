/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMDBasic
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMDSim

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.UniformExtend
import CslibFrontier.Probability.PMF.WeightedCoupling
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases

/-!
# Prefix-Free Merkle–Damgård Indifferentiability

This module proves the unregistered query-bounded indifferentiability step
`indiffAdvantage_prefixFreeMD_le` (`Q² / |H|` for compression-call budget `Q` over any decodable
prefix-free encoding `Cslib.Crypto.PRF.IsPrefixFreeEncoding`, after [CoronDodisMalinaudPuniya2005]),
and instantiates it concretely with `Cslib.Crypto.PRF.stopBitEncode` /
`Cslib.Crypto.PRF.stopBitDecode` (`indiffAdvantage_prefixFreeMD_stopBitEncode_le`).

The construction (`prefixFreeMDConstruction`), tree-tracking simulator (`simPrefixFreeMD`), and
per-call query bound (`simPrefixFreeMD_queryBounded`) are defined and re-exported from
`CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMDBasic`, while internal
coupling invariants from `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.PrefixFreeMDSim`
are imported privately so they are not re-exported.

## Scope

* **Information-theoretic / query-bounded model:** `indiffAdvantage_prefixFreeMD_le` and
  `indiffAdvantage_prefixFreeMD_stopBitEncode_le` are unregistered query-bounded steps (not the full
  cited endpoint theorems); they hold against arbitrary probabilistic distinguishers of
  compression-call cost at most `Q` (`IndiffDistinguisher.CostBounded`), with no computational
  runtime bound on `D` or `pfInv`.
* **Simulator query bound (no runtime bound):** `simPrefixFreeMD` is `noncomputable` and carries
  **no computational runtime bound** (`t_S`); `simPrefixFreeMD_queryBounded` certifies only
  `(simPrefixFreeMD iv pfInv).QueryBounded 1` (at most `1` ideal-functionality `F`-query **per
  `P`-call**, ignoring private uniform draws).
* **Citation status (unregistered step):** `[CoronDodisMalinaudPuniya2005]` is cited as background
  from Crossref/OpenAlex bibliographic metadata only; the primary PDF was not inspected locally, so
  internal theorem, section, and page locators or `CslibFrontierResults/` entries are omitted
  (tracking issue `#5293`).

## Main results

* `Cslib.Crypto.indiffAdvantage_prefixFreeMD_le`: prefix-free Merkle–Damgård query-bounded
  indifferentiability upper bound `Q² / |H|`.
* `Cslib.Crypto.indiffAdvantage_prefixFreeMD_stopBitEncode_le`: instantiation for `stopBitEncode`
  with `Q = qH * L + qF`.

## References

* [J.-S. Coron, Y. Dodis, C. Malinaud, and P. Puniya, *Merkle-Damgård Revisited: How to Construct
  a Hash Function*][CoronDodisMalinaudPuniya2005].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Probability.PMF Cslib.Crypto.PRF
open scoped ENNReal

/-! ### Unified weighted consistency tower and indifferentiability bound -/

private theorem mdPending_nonleaf_eq {M H B : Type} [DecidableEq M]
    [DecidableEq H] [DecidableEq B] {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    {st : MDIndiffCoupledState M H B} (hinv : MDIndiffGoodInv iv pf st)
    {p : H × B} {y : H} (hlu : st.table.lookup p = none)
    (hnonleaf : ∀ pref, st.tree p.1 = some pref → pfInv (pref ++ [p.2]) = none)
    (hfr : ¬mdIndiffTouched iv st.table y) (tr' : H → Option (List B)) (b' : Bool) :
    mdIndiffPending iv pf { st with table := (p, y) :: st.table, tree := tr', bad := b' } =
      mdIndiffPending iv pf st := by
  have hwalk := mdIndiffWalk_cons_nonleaf_eq hpf hpfInv hinv hlu hnonleaf hfr
  unfold mdIndiffPending
  congr 1
  exact List.filter_congr fun q _ => by rw [hwalk q.1]

private theorem mdStepLeafMiss_good {M H B : Type} [DecidableEq M]
    [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf) (f : H × B → H)
    {p : H × B} {st : MDIndiffCoupledState M H B} (hc : mdIndiffConsistent iv pf f st)
    {pref : List B} {m : M} (hlu : st.table.lookup p = none) (htr : st.tree p.1 = some pref)
    (hpfm : pf m = pref ++ [p.2]) (hcm : st.cacheF.lookup m = none)
    (hb : (mdIndiffStepLeafMiss st p m (f p)).bad = false) :
    mdIndiffConsistent iv pf f (mdIndiffStepLeafMiss st p m (f p)) ∧
      (mdIndiffStepLeafMiss st p m (f p)).table.length +
        mdIndiffPending iv pf (mdIndiffStepLeafMiss st p m (f p)) =
      st.table.length + mdIndiffPending iv pf st + 1 := by
  have hfp_eval : mdEval f iv (pf m) = f p := by
    rw [hpfm, mdEval_concat, mdIndiffWalk_eq_some_mdEval hc.2.2.1 (hc.2.1.tree_walk p.1 pref htr)]
  have hleaf := mdIndiffGoodInv_cons_leaf hpf hc.2.1 hlu htr hpfm
    (y := f p) (cf' := (m, f p) :: st.cacheF)
    (List.pairwise_cons.mpr ⟨fun q hq => bne_iff_ne.mp (List.lookup_eq_none_iff.mp hcm q hq),
      hc.2.1.cacheF_nodup⟩)
    (by simp) (fun m' hne => by rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne])
  have hp : mdIndiffPending iv pf (mdIndiffStepLeafMiss st p m (f p)) =
      mdIndiffPending iv pf st := by
    unfold mdIndiffPending mdIndiffStepLeafMiss
    simp only [List.filter_cons, hleaf.2.1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    congr 1
    exact List.filter_congr fun q hq => by
      rw [hleaf.2.2.2 q.1 (Ne.symm (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hcm q hq)))]
  refine ⟨⟨hb, hleaf.1,
    fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ rfl) (hc.2.2.1 e),
    fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hfp_eval) (hc.2.2.2 e)⟩, ?_⟩
  rw [hp]
  simp only [mdIndiffStepLeafMiss, List.length_cons]
  omega

private theorem mdStepNonLeaf_good {M H B : Type} [DecidableEq M]
    [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) {p : H × B} {st : MDIndiffCoupledState M H B}
    (hc : mdIndiffConsistent iv pf f st) (hlu : st.table.lookup p = none)
    (hnonleaf : ∀ pref, st.tree p.1 = some pref → pfInv (pref ++ [p.2]) = none)
    (hb : (st.bad || mdIndiffTouchedBool iv st.table (f p)) = false) :
    mdIndiffConsistent iv pf f (mdIndiffStepNonLeaf iv st p (f p)) ∧
      (mdIndiffStepNonLeaf iv st p (f p)).table.length +
        mdIndiffPending iv pf (mdIndiffStepNonLeaf iv st p (f p)) =
      st.table.length + mdIndiffPending iv pf st + 1 := by
  have hfr : ¬mdIndiffTouched iv st.table (f p) := by
    rw [← mdIndiffTouchedBool_eq_true_iff]
    simp only [hc.1, Bool.false_or] at hb
    simp only [hb, Bool.false_eq_true, not_false_eq_true]
  have hp := mdPending_nonleaf_eq hpf hpfInv hc.2.1 hlu hnonleaf hfr
    (mdIndiffUpdateTree st.tree p (f p)) (st.bad || mdIndiffTouchedBool iv st.table (f p))
  refine ⟨⟨hb, mdIndiffGoodInv_cons_nonleaf hpf hpfInv hc.2.1 hlu hnonleaf hfr _,
    fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ rfl) (hc.2.2.1 e),
    hc.2.2.2⟩, ?_⟩
  simp only [mdIndiffStepNonLeaf, List.length_cons, hp]
  omega

private theorem mdWeighted_P_step {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) (p : H × B) (st : MDIndiffCoupledState M H B)
    (hc : mdIndiffConsistent iv pf f st) (R : ℝ≥0∞)
    (g : H × MDIndiffCoupledState M H B → ℝ≥0∞)
    (hg : ∀ y ∈ (mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st).support,
      mdIndiffConsistent iv pf f y.2 → y.1 = f p →
      g y ≤ R * (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + mdIndiffPending iv pf y.2)) :
    weightedSupportSum (mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st)
        (fun y => mdIndiffConsistent iv pf f y.2 ∧ y.1 = f p) g ≤
      R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  unfold mdIndiffPhase1Handler
  dsimp only
  cases hlu : st.table.lookup p with
  | some y =>
    rw [weightedSupportSum_pure]
    split_ifs with h
    · exact hg _ (by simp [mdIndiffPhase1Handler, hlu]) h.1 h.2
    · exact zero_le
  | none =>
    simp only
    have hstep_map {F : H → MDIndiffCoupledState M H B}
        (htab : ∀ v, (p, v) ∈ (F v).table)
        (hcons_eq : ∀ hvb : mdIndiffConsistent iv pf f (F (f p)),
          (F (f p)).table.length + mdIndiffPending iv pf (F (f p)) =
            st.table.length + mdIndiffPending iv pf st + 1)
        (hmem_eq : ∀ (hgood : mdIndiffConsistent iv pf f (F (f p))),
          (f p, F (f p)) ∈ ((PMF.uniformOfFintype H).map fun v => (v, F v)).support →
          (f p, F (f p)) ∈ (mdIndiffPhase1Handler iv pfInv (.inr (.inr p)) st).support) :
        weightedSupportSum ((PMF.uniformOfFintype H).map fun v => (v, F v))
            (fun y => mdIndiffConsistent iv pf f y.2 ∧ y.1 = f p) g ≤
          R * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
      refine weightedSupportSum_uniformOfFintype_map_le _ _ g (f p) _
        (fun v hv hq => hv (hq.1.2.2.1 _ (htab v)).symm) fun hq => ?_
      have hs1 := hg (f p, F (f p)) (hmem_eq hq.1 (by simp)) hq.1 hq.2
      rwa [hcons_eq hq.1, pow_succ, ← mul_assoc] at hs1
    cases htr : st.tree p.1 with
    | none =>
      simp only
      refine hstep_map (F := mdIndiffStepNonLeaf iv st p) (fun _ => List.mem_cons_self)
        (fun hc' => ?_) (fun _ _ => by simp [mdIndiffPhase1Handler, hlu, htr])
      exact (mdStepNonLeaf_good hpf hpfInv f hc hlu
        (fun _ h => by
          rw [htr] at h
          simp at h)
        (by simpa [mdIndiffStepNonLeaf] using hc'.1)).2
    | some pref =>
      simp only
      cases hi : pfInv (pref ++ [p.2]) with
      | none =>
        simp only
        refine hstep_map (F := mdIndiffStepNonLeaf iv st p) (fun _ => List.mem_cons_self)
          (fun hc' => ?_) (fun _ _ => by simp [mdIndiffPhase1Handler, hlu, htr, hi])
        exact (mdStepNonLeaf_good hpf hpfInv f hc hlu
          (fun _ h => by
            rw [htr] at h
            cases h
            exact hi)
          (by simpa [mdIndiffStepNonLeaf] using hc'.1)).2
      | some m =>
        simp only
        have hpfm : pf m = pref ++ [p.2] := (hpfInv _ _).mp hi
        cases hcm : st.cacheF.lookup m with
        | some y =>
          simp only
          rw [weightedSupportSum_pure]
          split_ifs with h
          · have hleaf := mdIndiffGoodInv_cons_leaf hpf hc.2.1 hlu htr hpfm hc.2.1.cacheF_nodup
              hcm (fun _ _ => rfl)
            have hpend := mdIndiffPending_leaf_hit (st := st)
              (st' := { st with table := (p, y) :: st.table })
              rfl hc.2.1.cacheF_nodup (by simp [hcm]) hleaf.2.1 hleaf.2.2.1 hleaf.2.2.2
            have hlen : ({ st with table := (p, y) :: st.table }).table.length +
                mdIndiffPending iv pf { st with table := (p, y) :: st.table } =
                st.table.length + mdIndiffPending iv pf st := by
              simp
              omega
            rw [← hlen]
            exact hg _ (by simp [mdIndiffPhase1Handler, hlu, htr, hi, hcm]) h.1 h.2
          · exact zero_le
        | none =>
          simp only
          refine hstep_map (F := mdIndiffStepLeafMiss st p m) (fun _ => List.mem_cons_self)
            (fun hc' => ?_) (fun _ _ => by simp [mdIndiffPhase1Handler, hlu, htr, hi, hcm])
          exact (mdStepLeafMiss_good hpf f hc hlu htr hpfm hcm hc'.1).2

private theorem mdPhase2Blocks_weighted {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) {m : M} {pref suf : List B} (hcat : pf m = pref ++ suf)
    (h : H) (st : MDIndiffCoupledState M H B) (hc : mdIndiffConsistent iv pf f st)
    (hmc : (st.cacheF.lookup m).isSome) (hpref : mdIndiffWalk st.table iv pref = some h)
    (g : MDIndiffCoupledState M H B → ℝ≥0∞)
    (hg : ∀ x ∈ ((mdIndiffPhase2Blocks iv pfInv h suf).run st).support,
      mdIndiffConsistent iv pf f x.2 →
      g x.2 ≤ (Fintype.card H : ℝ≥0∞) ^ (x.2.table.length + mdIndiffPending iv pf x.2)) :
    weightedSupportSum ((mdIndiffPhase2Blocks iv pfInv h suf).run st)
        (fun x => mdIndiffConsistent iv pf f x.2) (fun x => g x.2) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  induction suf generalizing pref h st with
  | nil =>
    simp only [mdIndiffPhase2Blocks, StateT.run_pure, PMF.monad_pure_eq_pure,
      weightedSupportSum_pure]
    split_ifs
    exact hg (h, st) (by simp [mdIndiffPhase2Blocks, StateT.run_pure]) hc
  | cons b bs ih =>
    simp only [mdIndiffPhase2Blocks, StateT.run_bind, PMF.monad_bind_eq_bind]
    refine (weightedSupportSum_bind_le _ _
      (fun y : H × MDIndiffCoupledState M H B => mdIndiffConsistent iv pf f y.2 ∧ y.1 = f (h, b))
      (fun x : H × MDIndiffCoupledState M H B => mdIndiffConsistent iv pf f x.2)
      (fun x : H × MDIndiffCoupledState M H B => g x.2)
      (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + mdIndiffPending iv pf y.2))
      ?_ ?_).trans ?_
    · intro y hy1 x hx2 hxcons
      have hgrow1 := mdIndiffPhase1_P_mem_table iv pfInv (h, b) st hy1
      have hgrow2 := mdIndiffPhase2Blocks_grow iv pfInv y.1 bs y.2 x hx2
      have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb => by
        have hxb := hxcons.1
        rw [hgrow2.2.1 hb] at hxb
        exact Bool.noConfusion hxb
      have hyeq : y.1 = f (h, b) := (hxcons.2.2.1 _ (hgrow2.2.2.1 _ hgrow1)).symm
      have hyinv := (mdIndiffPhase2Step_preserves_goodInv hpf hpfInv hcat hc.2.1
        hmc hpref hy1 hybad).1
      exact ⟨⟨hybad, hyinv, fun e he => hxcons.2.2.1 e (hgrow2.2.2.1 e he),
        fun e he => hxcons.2.2.2 e (hgrow2.2.2.2.1 e he)⟩, hyeq⟩
    · intro y hy1 ⟨hycons, _⟩
      obtain ⟨_, hywalk, hycf⟩ := mdIndiffPhase2Step_preserves_goodInv hpf hpfInv hcat hc.2.1
        hmc hpref hy1 hycons.1
      exact ih (by simpa [List.append_assoc] using hcat) y.1 y.2 hycons (hycf ▸ hmc) hywalk
        fun x hx2 hxcons => hg x ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy1, hx2⟩) hxcons
    · change weightedSupportSum (mdIndiffPhase1Handler iv pfInv (.inr (.inr (h, b))) st) _ _ ≤ _
      simpa only [one_mul] using mdWeighted_P_step hpf hpfInv f (h, b) st hc 1
        (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + mdIndiffPending iv pf y.2))
        (fun _ _ _ _ => by rw [one_mul])

private theorem mdPhase2All_cons_step {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    {m : M} {ms : List M} {st : MDIndiffCoupledState M H B}
    (hinv : MDIndiffGoodInv iv pf st)
    (hmc : ∀ m' ∈ m :: ms, (st.cacheF.lookup m').isSome)
    (hpend : ∀ m', (st.cacheF.lookup m').isSome →
      (mdIndiffWalk st.table iv (pf m')).isNone → m' ∈ m :: ms)
    {y : H × MDIndiffCoupledState M H B}
    (hy1 : y ∈ ((mdIndiffPhase2Blocks iv pfInv iv (pf m)).run st).support)
    (hybad : y.2.bad = false) (hyinv : MDIndiffGoodInv iv pf y.2) :
    (∀ m' ∈ ms, (y.2.cacheF.lookup m').isSome) ∧
      ∀ m', (y.2.cacheF.lookup m').isSome →
        (mdIndiffWalk y.2.table iv (pf m')).isNone → m' ∈ ms := by
  have hgrow := mdIndiffPhase2Blocks_grow iv pfInv iv (pf m) st y hy1
  obtain ⟨_, hym, hycf⟩ := mdIndiffPhase2Blocks_preserves_goodInv hpf hpfInv (pref := [])
    (suf := pf m) rfl hinv (hmc m List.mem_cons_self) rfl hy1 hybad
  refine ⟨fun m' hm' => hycf ▸ hmc m' (List.mem_cons_of_mem _ hm'), fun m' hm' hnone => ?_⟩
  have hne : m' ≠ m := fun heq => by
    subst heq
    cases hw : mdIndiffWalk y.2.table iv (pf m') <;> simp [hw] at hym hnone
  have hold : (mdIndiffWalk st.table iv (pf m')).isNone := by
    cases hw : mdIndiffWalk st.table iv (pf m') with
    | none => rfl
    | some v => simp [mdIndiffWalk_mono_of_sub hgrow.2.2.1 hyinv.table_nodup hw] at hnone
  rcases List.mem_cons.mp (hpend m' (hycf ▸ hm') hold) with rfl | hrest
  · exact absurd rfl hne
  · exact hrest

private theorem mdPhase2All_weighted {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) (ms : List M) (st : MDIndiffCoupledState M H B)
    (hc : mdIndiffConsistent iv pf f st) (hmc : ∀ m ∈ ms, (st.cacheF.lookup m).isSome)
    (hpend : ∀ m, (st.cacheF.lookup m).isSome →
      (mdIndiffWalk st.table iv (pf m)).isNone → m ∈ ms) :
    weightedSupportSum ((mdIndiffPhase2All iv pf pfInv ms).run st)
        (fun x => mdIndiffConsistent iv pf f x.2)
        (fun x => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length) ≤
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  induction ms generalizing st with
  | nil =>
    have hp0 : mdIndiffPending iv pf st = 0 := by
      unfold mdIndiffPending
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp hnone
      have hlu := (List.lookup_eq_some_iff_mem
        (List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr hc.2.1.cacheF_nodup))).mpr hp
      exact List.not_mem_nil (hpend p.1 (by simp [hlu]) hnone)
    simp only [mdIndiffPhase2All, StateT.run_pure, PMF.monad_pure_eq_pure,
      weightedSupportSum_pure]
    split_ifs
    simp [hp0]
  | cons m ms ih =>
    simp only [mdIndiffPhase2All, StateT.run_bind, PMF.monad_bind_eq_bind]
    refine weightedSupportSum_bind_le _ _
      (fun y : H × MDIndiffCoupledState M H B => mdIndiffConsistent iv pf f y.2)
      (fun x : Unit × MDIndiffCoupledState M H B => mdIndiffConsistent iv pf f x.2)
      (fun x : Unit × MDIndiffCoupledState M H B => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length)
      (fun y => (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + mdIndiffPending iv pf y.2))
      ?_ ?_ |>.trans ?_
    · intro y hy1 x hx2 hxcons
      have hmon2 := mdIndiffPhase2All_mono iv pf pfInv ms y.2 x hx2
      have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb => by
        have hxb := hxcons.1
        rw [hmon2.1 hb] at hxb
        exact Bool.noConfusion hxb
      have hyinv := (mdIndiffPhase2Blocks_preserves_goodInv hpf hpfInv (pref := []) (suf := pf m)
        rfl hc.2.1 (hmc m List.mem_cons_self) rfl hy1 hybad).1
      exact ⟨hybad, hyinv, fun e he => hxcons.2.2.1 e (hmon2.2.1 e he),
        fun e he => hxcons.2.2.2 e (hmon2.2.2.1 e he)⟩
    · intro y hy1 hycons
      obtain ⟨h1, h2⟩ := mdPhase2All_cons_step hpf hpfInv hc.2.1 hmc hpend hy1 hycons.1
        hycons.2.1
      exact ih y.2 hycons h1 h2
    · exact mdPhase2Blocks_weighted hpf hpfInv f (pref := []) (suf := pf m) rfl iv st hc
        (hmc m List.mem_cons_self) rfl
        (fun s => (Fintype.card H : ℝ≥0∞) ^ (s.table.length + mdIndiffPending iv pf s))
        fun _ _ _ => le_rfl

private theorem mdCoupled_weighted_H {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} {pfInv : List B → Option M}
    (f : H × B → H) (b : Bool) (m : M) (cont : H → IndiffDistinguisher M H (H × B) H)
    (st : MDIndiffCoupledState M H B) (hc : mdIndiffConsistent iv pf f st) :
    weightedSupportSum (mdIndiffPhase1Handler iv pfInv (.inr (.inl m)) st)
        (fun y => mdIndiffConsistent iv pf f y.2 ∧ y.1 = mdEval f iv (pf m))
        (fun y => indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont y.1) b *
          (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + mdIndiffPending iv pf y.2)) ≤
      indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont (mdEval f iv (pf m))) b *
        (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  unfold mdIndiffPhase1Handler
  dsimp only
  cases hcm : st.cacheF.lookup m with
  | some z =>
    rw [weightedSupportSum_pure]
    split_ifs with h
    · have hzeq : mdEval f iv (pf m) = z := hc.2.2.2 _ (List.mem_of_lookup_eq_some hcm)
      rw [hzeq]
      simp [mdIndiffPending]
    · exact zero_le
  | none =>
    refine weightedSupportSum_uniformOfFintype_map_le _ _ _ (mdEval f iv (pf m)) _
      (fun v hv hq => hv (hq.1.2.2.2 _ List.mem_cons_self).symm) fun hq => ?_
    have hnone_m : mdIndiffWalk st.table iv (pf m) = none := by
      cases hw : mdIndiffWalk st.table iv (pf m) with
      | none => rfl
      | some v =>
        have := hc.2.1.completed_eq_cache m v hw
        simp [hcm] at this
    have hp : mdIndiffPending iv pf (mdIndiffStepHMiss st m (mdEval f iv (pf m))) =
        mdIndiffPending iv pf st + 1 := by
      simp [mdIndiffStepHMiss, mdIndiffPending, hnone_m]
    dsimp only
    rw [hp, ← add_assoc, pow_succ, ← mul_assoc]
    simp [mdIndiffStepHMiss]

private theorem mdIndiffConsistent_pullback {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    (iv : H) (pf : M → List B) (pfInv : List B → Option M) (f : H × B → H)
    {cont : ProbOracleComp (IndiffSpec M H (H × B) H) Bool}
    {y2 x2 : MDIndiffCoupledState M H B} {b : Bool}
    (hx : (b, x2) ∈ (mdIndiffCoupledFrom iv pf pfInv cont y2).support)
    (hxcons : mdIndiffConsistent iv pf f x2)
    (hinv : y2.bad = false → MDIndiffGoodInv iv pf y2) :
    mdIndiffConsistent iv pf f y2 := by
  have hmon := mdIndiffCoupled_run_mono iv pf pfInv cont y2 x2 b hx
  have hybad : y2.bad = false := Bool.eq_false_iff.mpr fun hb =>
    Bool.noConfusion ((hmon.1 hb).symm.trans hxcons.1)
  exact ⟨hybad, hinv hybad, fun e he => hxcons.2.2.1 e (hmon.2.1 e he),
    fun e he => hxcons.2.2.2 e (hmon.2.2 e he)⟩

private theorem mdCoupled_weighted_bind {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} {pfInv : List B → Option M}
    (f : H × B → H) (b : Bool) (q : ℕ ⊕ M ⊕ H × B)
    (cont : probOracleSpec (IndiffSpec M H (H × B) H) q →
      ProbOracleComp (IndiffSpec M H (H × B) H) Bool)
    (st : MDIndiffCoupledState M H B)
    (Qy : probOracleSpec (IndiffSpec M H (H × B) H) q × MDIndiffCoupledState M H B → Prop)
    {realVal : ℝ≥0∞}
    (hreal : indiffRealFixed (prefixFreeMDConstruction iv pf) f
      (PFunctor.FreeM.bind
        (OracleComp.query (spec := probOracleSpec (IndiffSpec M H (H × B) H)) q) cont) b =
      realVal)
    (hback : ∀ y1 y2, (y1, y2) ∈ (mdIndiffPhase1Handler iv pfInv q st).support →
      ∀ x2, (b, x2) ∈ (mdIndiffCoupledFrom iv pf pfInv (cont y1) y2).support →
      mdIndiffConsistent iv pf f x2 → mdIndiffConsistent iv pf f y2 ∧ Qy (y1, y2))
    (hih : ∀ y ∈ (mdIndiffPhase1Handler iv pfInv q st).support,
      mdIndiffConsistent iv pf f y.2 → Qy y →
      weightedSupportSum (mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2)
        (fun x => x.1 = b ∧ mdIndiffConsistent iv pf f x.2)
        (fun x => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length) ≤
      indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont y.1) b *
        (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + mdIndiffPending iv pf y.2))
    (hstep : weightedSupportSum (mdIndiffPhase1Handler iv pfInv q st)
      (fun y => mdIndiffConsistent iv pf f y.2 ∧ Qy y)
      (fun y => indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont y.1) b *
        (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + mdIndiffPending iv pf y.2)) ≤
      realVal * (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st)) :
    weightedSupportSum ((mdIndiffPhase1Handler iv pfInv q st).bind fun y =>
        mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2)
      (fun x => x.1 = b ∧ mdIndiffConsistent iv pf f x.2)
      (fun x => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length) ≤
    indiffRealFixed (prefixFreeMDConstruction iv pf) f
      (PFunctor.FreeM.bind
        (OracleComp.query (spec := probOracleSpec (IndiffSpec M H (H × B) H)) q) cont) b *
      (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  rw [hreal]
  refine (weightedSupportSum_bind_le (mdIndiffPhase1Handler iv pfInv q st)
    (fun y => mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2)
    (fun y => mdIndiffConsistent iv pf f y.2 ∧ Qy y)
    (fun x : Bool × MDIndiffCoupledState M H B => x.1 = b ∧ mdIndiffConsistent iv pf f x.2)
    (fun x : Bool × MDIndiffCoupledState M H B => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length)
    (fun y => indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont y.1) b *
      (Fintype.card H : ℝ≥0∞) ^ (y.2.table.length + mdIndiffPending iv pf y.2))
    (fun ⟨y1, y2⟩ hy ⟨xb, x2⟩ hx hxcons => by
      obtain rfl : xb = b := hxcons.1
      exact hback y1 y2 hy x2 hx hxcons.2)
    (fun y hy h => hih y hy h.1 h.2)).trans hstep

private theorem mdCoupled_weighted {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [DecidableEq B]
    {iv : H} {pf : M → List B} (hpf : IsPrefixFreeEncoding pf)
    {pfInv : List B → Option M} (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (f : H × B → H) (D : ProbOracleComp (IndiffSpec M H (H × B) H) Bool) (b : Bool)
    (st : MDIndiffCoupledState M H B) (hc : mdIndiffConsistent iv pf f st) :
    weightedSupportSum (mdIndiffCoupledFrom iv pf pfInv D st)
        (fun x => x.1 = b ∧ mdIndiffConsistent iv pf f x.2)
        (fun x => (Fintype.card H : ℝ≥0∞) ^ x.2.table.length) ≤
      indiffRealFixed (prefixFreeMDConstruction iv pf) f D b *
        (Fintype.card H : ℝ≥0∞) ^ (st.table.length + mdIndiffPending iv pf st) := by
  induction D using OracleComp.induction generalizing st with
  | pure a =>
    unfold mdIndiffCoupledFrom indiffRealFixed
    simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
      weightedSupportSum_map]
    by_cases hab : b = a
    · subst hab
      rw [PMF.pure_apply_self, one_mul]
      exact (weightedSupportSum_mono (fun _ _ h => h.2) (fun _ _ _ => le_rfl)).trans
        (mdPhase2All_weighted hpf hpfInv f st.hQueries st hc
          hc.2.1.hQueries_in_cache hc.2.1.pending_in_hQueries)
    · rw [PMF.pure_apply_of_ne _ _ hab, zero_mul]
      refine le_of_eq (tsum_eq_zero_iff.mpr fun x => ?_)
      split_ifs with h
      · exact absurd h.1.symm hab
      · exact mul_zero _
  | query_bind q cont ih =>
    have heq : mdIndiffCoupledFrom iv pf pfInv
        (PFunctor.FreeM.bind
          (OracleComp.query (spec := probOracleSpec (IndiffSpec M H (H × B) H)) q) cont) st =
        (mdIndiffPhase1Handler iv pfInv q st).bind fun y =>
          mdIndiffCoupledFrom iv pf pfInv (cont y.1) y.2 := by
      rw [PFunctor.FreeM.bind_eq_bind]
      simp only [mdIndiffCoupledFrom, interpret_bind, interpret_query, StateT.run_bind,
        PMF.monad_bind_eq_bind, PMF.bind_bind]
      rfl
    rw [heq]
    rcases q with n | (m | p)
    · refine mdCoupled_weighted_bind f b (.inl n) cont st (fun _ => True)
        (realVal := ((ProbComp.unifOracle n).bind fun i =>
          indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont i)) b)
        ?_ ?_ (fun y _ hy _ => ih y.1 y.2 hy) ?_
      · rw [PFunctor.FreeM.bind_eq_bind]
        simp [indiffRealFixed, interpret_bind, interpret_query, PMF.monad_bind_eq_bind]
      · intro y1 y2 hy x2 hx hxcons
        obtain rfl : y2 = st := by
          supp_cases hy [mdIndiffPhase1Handler, StateT.lift]
          rfl
        exact ⟨mdIndiffConsistent_pullback iv pf pfInv f hx hxcons fun _ => hc.2.1, trivial⟩
      · have hstep : mdIndiffPhase1Handler iv pfInv (.inl n) st =
            (ProbComp.unifOracle n).map (·, st) := by
          simp [mdIndiffPhase1Handler, StateT.lift, PMF.monad_bind_eq_bind,
            PMF.monad_pure_eq_pure, PMF.map, Function.comp_def]
        rw [hstep, weightedSupportSum_map]
        rw [(weightedSupportSum_mono (fun _ _ _ => trivial) fun _ _ _ => le_rfl).antisymm
          (weightedSupportSum_mono (fun _ _ _ => ⟨hc, trivial⟩) fun _ _ _ => le_rfl),
          weightedSupportSum_univ_eq, PMF.bind_apply, ← ENNReal.tsum_mul_right]
        exact le_of_eq (tsum_congr fun i => by rw [mul_assoc])
    · refine mdCoupled_weighted_bind f b (.inr (.inl m)) cont st
        (fun y => y.1 = mdEval f iv (pf m))
        (realVal := indiffRealFixed (prefixFreeMDConstruction iv pf) f
          (cont (mdEval f iv (pf m))) b)
        ?_ ?_ (fun y _ hy _ => ih y.1 y.2 hy) (mdCoupled_weighted_H f b m cont st hc)
      · rw [PFunctor.FreeM.bind_eq_bind]
        simp [indiffRealFixed, prefixFreeMDConstruction, interpret_bind, interpret_query,
          interpret_mdIter_pure, PMF.monad_bind_eq_bind, PMF.pure_bind]
      · intro y1 y2 hy x2 hx hxcons
        refine ⟨mdIndiffConsistent_pullback iv pf pfInv f hx hxcons fun hybad =>
          mdIndiffPhase1_preserves_goodInv hpf hpfInv (.inr (.inl m)) st hc.2.1 y1 y2 hy hybad,
          ?_⟩
        unfold mdIndiffPhase1Handler at hy
        cases hcm : st.cacheF.lookup m with
        | some z =>
          simp only [hcm] at hy
          supp_cases hy
          exact (hc.2.2.2 _ (List.mem_of_lookup_eq_some hcm)).symm
        | none =>
          simp only [hcm] at hy
          supp_cases hy
          exact (hxcons.2.2.2 _
            ((mdIndiffCoupled_run_mono _ _ _ _ _ _ _ hx).2.2 _ List.mem_cons_self)).symm
    · refine mdCoupled_weighted_bind f b (.inr (.inr p)) cont st (fun y => y.1 = f p)
        (realVal := indiffRealFixed (prefixFreeMDConstruction iv pf) f (cont (f p)) b)
        ?_ ?_ (fun y _ hy _ => ih y.1 y.2 hy)
        (mdWeighted_P_step hpf hpfInv f p st hc _ _ fun _ _ _ hy1 => by rw [hy1])
      · rw [PFunctor.FreeM.bind_eq_bind]
        simp [indiffRealFixed, interpret_bind, interpret_query, PMF.monad_bind_eq_bind,
          PMF.pure_bind]
      · intro y1 y2 hy x2 hx hxcons
        exact ⟨mdIndiffConsistent_pullback iv pf pfInv f hx hxcons fun hybad =>
            mdIndiffPhase1_preserves_goodInv hpf hpfInv (.inr (.inr p)) st hc.2.1
              y1 y2 hy hybad,
          (hxcons.2.2.1 _ ((mdIndiffCoupled_run_mono _ _ _ _ _ _ _ hx).2.1 _
            (mdIndiffPhase1_P_mem_table iv pfInv p st hy))).symm⟩

open scoped Classical in
/-- **Unregistered query-bounded step** (not the full cited endpoint theorem; after
[CoronDodisMalinaudPuniya2005], tracking issue `#5293`): iterating any decodable prefix-free
encoding `pf` gives advantage at most `Q² / |H|` against `simPrefixFreeMD iv pfInv` for any
distinguisher `D` of compression-call cost at most `Q`. Here `simPrefixFreeMD` is `noncomputable`
and carries **no computational runtime bound** (`t_S`), only the per-`P`-call `F`-query bound
`QueryBounded 1` (`simPrefixFreeMD_queryBounded`), and there is no runtime restriction on `D` or
`pfInv`. -/
theorem indiffAdvantage_prefixFreeMD_le {M H B : Type} [DecidableEq M]
    [Fintype H] [Nonempty H] [DecidableEq H] [Fintype B] [DecidableEq B] (iv : H)
    (pf : M → List B) (hpf : IsPrefixFreeEncoding pf)
    (pfInv : List B → Option M) (hpfInv : ∀ blks m, pfInv blks = some m ↔ pf m = blks)
    (D : IndiffDistinguisher M H (H × B) H) (Q : ℕ)
    (hQ : D.CostBounded (mdIndiffCost pf) Q) :
    indiffAdvantage (prefixFreeMDConstruction iv pf) (indiffEagerUniformFunc (H × B) H)
      (indiffLazyUniformRO M H) (simPrefixFreeMD iv pfInv) D ≤
      (Q : ℝ) ^ 2 / Fintype.card H := by
  rw [indiffAdvantage_eq, indiffEagerUniformFunc, indiffRealGame_eagerOracle]
  have hdom (b : Bool) :
      (mdIndiffCoupledRun iv pf pfInv D).toOuterMeasure {x | x.1 = b ∧ ¬(x.2.bad = true)} ≤
        ((PMF.uniformOfFintype (H × B → H)).bind
          (fun f => indiffRealFixed (prefixFreeMDConstruction iv pf) f D)) b := by
    refine toOuterMeasure_good_le_of_weighted
      (PMF.uniformOfFintype (H × B → H))
      (fun f => indiffRealFixed (prefixFreeMDConstruction iv pf) f D)
      (mdIndiffCoupledRun iv pf pfInv D) (fun s => s.bad = true)
      (fun f s => ∀ p ∈ s.table, f p.1 = p.2)
      (fun s => (Fintype.card H : ℝ≥0∞) ^ s.table.length) b ?_ ?_
    · intro s hsupp hgood
      have hinv := (mdIndiffCoupledRun_good_inv_and_done hpf hpfInv D hsupp
        (Bool.eq_false_iff.mpr hgood)).1
      rw [toOuterMeasure_uniformOfFintype_forall_mem s.table hinv.table_nodup,
        ENNReal.mul_inv_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]
    · intro f
      have hc0 : mdIndiffConsistent iv pf f (mdIndiffCoupledInit iv) :=
        ⟨rfl, mdIndiffGoodInv_init iv pf hpf, fun _ h => by simp [mdIndiffCoupledInit] at h,
          fun _ h => by simp [mdIndiffCoupledInit] at h⟩
      have hw := mdCoupled_weighted hpf hpfInv f D b (mdIndiffCoupledInit iv) hc0
      have hp0 : (mdIndiffCoupledInit (M := M) (B := B) iv).table.length +
          mdIndiffPending iv pf (mdIndiffCoupledInit iv) = 0 := by
        simp [mdIndiffCoupledInit, mdIndiffPending]
      rw [hp0, pow_zero, mul_one] at hw
      refine le_trans ?_ hw
      unfold weightedSupportSum
      rw [tsum_prod', tsum_eq_single b]
      · refine tsum_le_tsum fun s => ?_
        by_cases hsupp : (b, s) ∈ (mdIndiffCoupledRun iv pf pfInv D).support
        · split_ifs with h1 h2
          · exact le_rfl
          · exact absurd ⟨rfl, (mdIndiffCoupledRun_good_inv_and_done hpf hpfInv D hsupp
              (Bool.eq_false_iff.mpr h1.1)).2 f h1.2⟩ h2
          · exact zero_le
          · exact zero_le
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp]
          simp
      · intro c hc
        exact tsum_eq_zero_iff.mpr fun s => by simp [hc]
  have hdiff := abs_sub_le_of_good_le _ _ (mdIndiffCoupledRun iv pf pfInv D)
    (fun s => s.bad = true) (mdIndiffCoupledRun_map_fst iv pf pfInv D) hdom
  have hbad := mdIndiffCoupledRun_bad_le iv pf pfInv hQ
  have hH : (Fintype.card H : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ennreal_to_real at hbad
  push_cast at hbad
  rw [← div_eq_mul_inv] at hbad
  exact hdiff.trans hbad

/-! ### Instantiation with `Cslib.Crypto.PRF.stopBitEncode` -/

/-- **Unregistered query-bounded step** (instantiation of `indiffAdvantage_prefixFreeMD_le` with
`stopBitEncode`; after [CoronDodisMalinaudPuniya2005], tracking issue `#5293`): for any
distinguisher `D` making at most `qH` hash queries of at most `L` payload blocks each and at most
`qF` compression queries (`Q = qH * L + qF`), the distinguishing advantage against the
`noncomputable` simulator `simPrefixFreeMD iv stopBitDecode` (which carries **no computational
runtime bound**, only `QueryBounded 1` by `simPrefixFreeMD_queryBounded`) is at most
`(qH * L + qF)² / |H|`, with no runtime restriction on `D`. -/
theorem indiffAdvantage_prefixFreeMD_stopBitEncode_le {n : ℕ} {H : Type}
    [Fintype H] [Nonempty H] [DecidableEq H] (iv : H)
    (D : IndiffDistinguisher {m : List (BitString n) // m ≠ []} H
      (H × BitString (n + 1)) H)
    (qH L qF : ℕ)
    (hH : D.CostBounded mdIndiffCountH qH)
    (hLen : ProbOracleComp.QueriesSatisfy (mdIndiffPayloadLenLe L) D)
    (hF : D.CostBounded mdIndiffCountP qF) :
    indiffAdvantage
      (prefixFreeMDConstruction iv
        (fun m : {m : List (BitString n) // m ≠ []} => stopBitEncode m.val))
      (indiffEagerUniformFunc (H × BitString (n + 1)) H)
      (indiffLazyUniformRO {m : List (BitString n) // m ≠ []} H)
      (simPrefixFreeMD iv stopBitDecode) D ≤
      ((qH * L + qF : ℕ) : ℝ) ^ 2 / Fintype.card H := by
  have hcostH : D.CostBounded
      (fun | .inl (m : {m : List (BitString n) // m ≠ []}) => (stopBitEncode m.val).length
           | .inr _ => 0) (qH * L) :=
    hH.mul_of_le_of_queriesSatisfy hLen fun
      | .inl _, _ | .inr (.inr _), _ => Nat.zero_le _
      | .inr (.inl m), hlen => by simpa [mdIndiffPayloadLenLe, mdIndiffCountH] using hlen
  have hQ : D.CostBounded
      (mdIndiffCost (fun m : {m : List (BitString n) // m ≠ []} => stopBitEncode m.val))
      (qH * L + qF) := by
    refine (hcostH.add hF).of_le fun q => ?_
    rcases q with r | (m | p) <;> simp [mdIndiffCost, mdIndiffCountP]
  exact indiffAdvantage_prefixFreeMD_le iv _ (isPrefixFreeEncoding_stopBitEncode n)
    stopBitDecode stopBitDecode_eq_some_iff D (qH * L + qF) hQ

end Cslib.Crypto
