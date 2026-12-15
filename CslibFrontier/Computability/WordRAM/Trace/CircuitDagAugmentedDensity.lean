/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagConstDensity
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmented
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagUpstream
import all CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph

/-!
# Constant-density consumer bounds for `augmentedDagSlice` and `augmentedDag`

This module discharges `Dag.argPrevPredDesc ≠ .unknown` at constant `budget = 4` across all six
`.subst` sites of `augmentedDagSlice` and composes `OutPreBound` and `ArgPrevOk` across every
component of `DagState.buildAugmentedGraphRaw`, yielding an explicit polynomial step bound
`augRemBound` such that `Dag.prevConsumerWith`, `Dag.upstreamWith`, `Dag.terminalPortWith`, and
`Dag.pairWordsWith` never return `.unknown` / `none` and agree identically with `PairSweep`.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean Circuits.Boolean.WireExpr Circuits.Boolean.Dag
open BitonicSort (arity sortTraceSize)
open Jobs PublicCount

private theorem allGates_subst {D : AugDag} (hD : D.ChildrenEarlier) {i n m : ℕ} {ρ : SubstExpr}
    (hx : D.nodes[i]? = some (.subst n m ρ)) (hm : 0 < m) :
    D.allGates.getD i false = false := by
  rw [allGates_getD_eq_fold, D.fold_of_getElem? DagNode.allGatesStep false hx
    (fun _ => hD.lt hx) (fun _ _ h => DagNode.allGatesStep_congr _ h)]
  simp [DagNode.allGatesStep]
  omega

/-! ### Bounding the number of comparator leaves meeting an interval -/

private theorem leafOverlapCount_le_of_subset {r lo hi qLo qHi start len : ℕ}
    (subset : ∀ q, qLo ≤ q → q < qHi → lo < (2 * q + 2) * r → 2 * q * r < hi →
      start ≤ q ∧ q < start + len) :
    leafOverlapCount r lo hi qLo qHi ≤ len := by
  unfold leafOverlapCount
  conv_rhs => rw [← List.length_range' (s := start) (step := 1) (n := len)]
  apply (List.Nodup.filter _ (List.nodup_range' 1)).length_le_of_subset
  intro q hq
  rw [List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hq
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hq
  exact List.mem_range'_1.mpr (subset q h₁ (by omega) h₃ h₄)

private theorem leafOverlapCount_le_of_lo_ge {r lo hi qHi cut : ℕ}
    (hlo : cut * r ≤ lo) :
    leafOverlapCount r lo hi 0 qHi ≤ (2 * qHi - cut + 1) / 2 := by
  apply leafOverlapCount_le_of_subset (start := cut / 2)
  intro q _ hq hu _
  have := Nat.lt_of_mul_lt_mul_right (hlo.trans_lt hu)
  omega

private theorem leafOverlapCount_le_of_hi_le {r lo hi qLo qHi cut : ℕ}
    (hhi : hi ≤ cut * r) :
    leafOverlapCount r lo hi qLo qHi ≤ (cut - 2 * qLo + 1) / 2 := by
  apply leafOverlapCount_le_of_subset (start := qLo)
  intro q hq _ _ hu
  have := Nat.lt_of_mul_lt_mul_right (hu.trans_le hhi)
  omega

/-- An output selecting either constant is a hit, both in the over-approximating
support and for the exact predecessor predicate. -/
private theorem subst_const_hit {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {i n m wire pos : ℕ} {ρ : SubstExpr}
    (hx : D.nodes[i]? = some (.subst n m ρ)) (fuel : ℕ)
    (hw : n ≤ wire) (hw' : wire < n + 2) (hp : pos < m)
    (hev : ρ.eval pos = .inr (decide (wire = n + 1))) :
    let sup := D.outSupportDesc K fuel i wire
    sup.1 ≤ pos ∧ pos < sup.2 ∧ D.evalPred K D.nodes.length [.out i none] wire pos = true := by
  have hout : (D.code i).2[pos]? = some wire := by
    rw [hD.code_eq hx]
    simp only [DagNode.eval, getElem?_map_range, hp, ↓reduceIte, SubstExpr.subst_eq_eval,
      dagSubstWire, Option.some.injEq, hev]
    by_cases h : wire = n + 1
    · simp [h]
    · simp [h]
      omega
  obtain ⟨lo, hi⟩ := outSupportDesc_spec hD hB hK fuel i (w := wire) (o := pos)
    (by rw [hD.code_eq hx]; simpa [DagNode.eval] using hp) hout
  refine ⟨lo, hi, ?_⟩
  have hi' := (List.getElem?_eq_some_iff.mp hx).1
  rw [evalPred_out_none, D.outDesc_eq hD hK _ _ hi', hout]
  simp [evalPred]

/-- Lift a hit through a substitution selecting an input. Use the same output
lookup for support containment and for the exact predicate. -/
private theorem subst_input_hit {D : AugDag} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {i n m wire pos u : ℕ} {ρ : SubstExpr}
    (hx : D.nodes[i]? = some (.subst n m ρ)) (hp : pos < m)
    (hev : ρ.eval pos = .inl u) (hu : u < n) {steps : List PredStep} {sup : ℕ × ℕ}
    (hit : sup.1 ≤ u ∧ u < sup.2 ∧ D.evalPred K D.nodes.length steps wire u = true) :
    let image := D.childSupportImage K i sup.1 sup.2
    image.1 ≤ pos ∧ pos < image.2 ∧
      D.evalPred K D.nodes.length (.out i (some n) :: steps) wire pos = true := by
  have hout : (D.code i).2[pos]? = some u := by
    rw [hD.code_eq hx]
    simp [DagNode.eval, hp, dagSubstWire, hev]
  obtain ⟨lo, hi⟩ := childSupportImage_spec hD hK (c := i) (lo := sup.1) (hi := sup.2)
    (o := pos) (u := u) (by rw [hD.code_eq hx]; simpa [DagNode.eval] using hp)
    hout (by rw [D.inputs_of_getElem? hx]; exact hu) hit.1 hit.2.1
  refine ⟨lo, hi, ?_⟩
  have hi' := (List.getElem?_eq_some_iff.mp hx).1
  rw [evalPred_out_some, D.outDesc_eq hD hK _ _ hi', hout]
  simp [hu, hit.2.2]

/-- A substitution has no argument wires. Search continues directly in the other
child, tracing the predicate through the substitution on the image of its support. -/
private theorem search_comp_subst {D : AugDag} (hD : D.ChildrenEarlier)
    {K : DagCache} (hK : K.Valid D) {i d c n m fuel budget lo hi lim wire : ℕ} {ρ : SubstExpr}
    {steps : List PredStep} (hx : D.nodes[i]? = some (.comp n d c))
    (hc : D.nodes[c]? = some (.subst n m ρ)) (hm : 0 < m) (hf : i < fuel)
    (next : lo < hi → d < fuel - 1 →
      let img := D.childSupportImage K c lo hi
      D.argPrevPredDesc K D.allGates D.nodes.length (fuel - 1) budget d
        (.out c (some n) :: steps) wire img.1 img.2 lim ≠ .unknown) :
    D.argPrevPredDesc K D.allGates D.nodes.length fuel budget i steps wire lo hi lim ≠
      .unknown := by
  have hd := hD.lt hx (j := d) (by simp [DagNode.children])
  have hc0 : K.arity c = 0 := by
    rw [cacheArity hK c, hD.code_eq hc]
    simp [DagNode.eval, dagArity]
  cases fuel with
  | zero => omega
  | succ fuel =>
    by_cases he : lim = 0 ∨ hi ≤ lo
    · simp [argPrevPredDesc, he]
    have hlim : ¬ (lim ≤ 0 ∨ false = true) := by
      simp
      omega
    have h := next (by omega) (by omega)
    simp only [argPrevPredDesc, he, ↓reduceIte, hx, hc0, allGates_subst hD hc hm, hlim,
      Nat.sub_zero]
    split
    · simp
    · contradiction
    · simp

/-- An argument bound and a fanout bound suffice for substitution. The constant
gates still need a search guarantee for their output supports. -/
private theorem argPrevOk_subst_bound {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget i n m d c C B : ℕ} {ρ : SubstExpr}
    (hx : D.nodes[i]? = some (.comp n d c))
    (hxc : D.nodes[c]? = some (.subst n m ρ)) (hnd : ρ.Nondeg)
    (hd : ArgPrevOk D K budget d C) (hfan : ρ.fanout ≤ B) (hpos : 1 ≤ B)
    (hPred : ∀ fuel wire k, d < fuel → fuel ≤ D.nodes.length → n ≤ wire → wire < n + 2 →
      let sup := D.outSupportDesc K fuel c wire
      D.argPrevPredDesc K D.allGates D.nodes.length fuel budget d [.out c none] wire
        sup.1 sup.2 k ≠ .unknown) :
    ArgPrevOk D K budget i (B * C + 2) := by
  refine (argPrevOk_comp_subst hD hB hK hx hxc hnd hd hd.toInput ?_).mono ?_
  · intro fl wire k hi hn
    have := hD.lt hx (j := d) (by simp [DagNode.children])
    exact hPred (fl - 1) wire k (by omega) (by omega)
  · have h := Nat.mul_le_mul_right C hfan
    have h' := Nat.mul_le_mul_right C hpos
    omega

/-- Every slot before the end of a valid comparator leaf is in the trace. -/
theorem lt_traceWidth_of_lt_leaf_end {d q u R : ℕ} (hd : 1 ≤ d) (hq : q < 2 ^ (d - 1))
    (hu : u < (2 * q + 2) * R) : u < arity d * R := by
  have h := Nat.mul_le_mul_left 2 hq
  rw [Nat.mul_succ, mul_pow_sub_one (Nat.ne_of_gt hd)] at h
  exact hu.trans_le (Nat.mul_le_mul_right R (by simpa using h))

/-- With both constant wires present at every comparator leaf, no search
outside the interval of hits is needed. -/
private theorem argPrevOk_subst_all_hits {D : AugDag} (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded) {K : DagCache} (hK : K.Valid D)
    {budget i n idx c C B d R : ℕ} {ρ : SubstExpr}
    (hx : D.nodes[i]? = some (.comp n idx c))
    (hxc : D.nodes[c]? = some (.subst n (arity d * R) ρ)) (hnd : ρ.Nondeg)
    (hc : ArgPrevOk D K budget idx C) (hfan : ρ.fanout ≤ B) (hpos : 1 ≤ B)
    (hd : 1 ≤ d) (hbg : 1 ≤ budget) (search : SearchComplete D K idx R (2 ^ (d - 1)))
    (hit : ∀ b q, q < 2 ^ (d - 1) →
      ∃ u, 2 * q * R ≤ u ∧ u < (2 * q + 2) * R ∧ ρ.eval u = .inr b) :
    ArgPrevOk D K budget i (B * C + 2) := by
  refine argPrevOk_subst_bound hD hB hK hx hxc hnd hc hfan hpos ?_
  intro fl wire lim hfl hfln hw1 hw2 sup
  apply search fl budget _ wire sup.1 sup.2 lim 0 (2 ^ (d - 1)) hfl hfln
    (Nat.two_pow_pos _) le_rfl
  · intro q _ hq
    obtain ⟨u, hlo, hhi, hev⟩ := hit (decide (wire = n + 1)) q hq
    exact ⟨u, hlo, hhi, subst_const_hit hD hB hK hxc fl hw1 hw2
      (lt_traceWidth_of_lt_leaf_end hd hq hhi) hev⟩
  · simpa [leafOverlapCount] using hbg

/-! ### Sites #1 & #3: `buildCompactLookupRaw` (`budget ≥ 1`) -/

private theorem fanout_compactLookupSubstExprRaw (w ticks progLen : ℕ)
    (opcodes argsA argsB argsC : List ℕ) :
    (compactLookupSubstExprRaw w ticks progLen opcodes argsA argsB argsC).fanout ≤
      pcBits progLen + 1 + (5 + (w + (w + w))) := by
  unfold compactLookupSubstExprRaw
  dsimp only
  by_cases hk : pcBits progLen = 0
  · simp [hk, SubstExpr.fanout]
  · simp [hk, SubstExpr.fanout, WireExpr.fanout]

private theorem compactLookupSubstExprRaw_row_hit (w ticks progLen : ℕ)
    (opcodes argsA argsB argsC : List ℕ) (b : Bool) :
    let k := pcBits progLen
    let v := 5 + (w + (w + w))
    let R := k + 1 + v
    let d := batchLookupCircuit.depth ticks k
    ∀ q < 2 ^ (d - 1), 1 ≤ d →
      ∃ u, 2 * q * R ≤ u ∧ u < (2 * q + 2) * R ∧
        (compactLookupSubstExprRaw w ticks progLen opcodes argsA argsB argsC).eval u = .inr b := by
  dsimp only
  set k := pcBits progLen
  set v := 5 + (w + (w + w))
  set R := k + 1 + v
  intro q _ _
  have before {row stop col : ℕ} (hr : row < stop) (hc : col < R) :
      col + R * row < stop * R := by
    have h := Nat.mul_le_mul_right R (show row + 1 ≤ stop from hr)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm row] at h
    omega
  have skip (start row col : ℕ) (h : start ≤ row) :
      col + R * row = start * R + (col + R * (row - start)) := by
    rw [Nat.mul_sub, Nat.mul_comm start]
    have := Nat.mul_le_mul_left R h
    omega
  -- Work with a row and column until the final conversion to a flat address.
  suffices ∃ row col, 2 * q ≤ row ∧ row < 2 * q + 2 ∧ col < R ∧
      (compactLookupSubstExprRaw w ticks progLen opcodes argsA argsB argsC).eval
        (col + R * row) = .inr b by
    obtain ⟨row, col, hlo, hhi, hc, he⟩ := this
    have h := Nat.mul_le_mul_right R hlo
    rw [Nat.mul_comm row] at h
    exact ⟨col + R * row, by omega, before hhi hc, he⟩
  unfold compactLookupSubstExprRaw
  dsimp only
  cases b with
  | false =>
    -- Query and padding rows have a false value bit. Source rows have a false marker.
    by_cases hq : 2 * q < ticks
    · refine ⟨2 * q, k + 1, le_rfl, by omega, by omega, ?_⟩
      rw [SubstExpr.eval_cond_zero_of_lt (before hq (by omega)), SubstExpr.eval_cond_add (by omega),
        show 1 + R * (2 * q) = 1 + 0 + R * (2 * q) from rfl, SubstExpr.eval_cond_add (by omega)]
      rfl
    by_cases hs : 2 * q < ticks + 2 ^ k
    · refine ⟨2 * q, k + 0, le_rfl, by omega, by omega, ?_⟩
      rw [skip ticks _ _ (by omega), SubstExpr.eval_cond_zero_add,
        SubstExpr.eval_cond_zero_of_lt (before (stop := 2 ^ k) (by omega) (by omega)),
        SubstExpr.eval_cond_add (by omega), SubstExpr.eval_cond_of_lt (by omega)]
      rfl
    · refine ⟨2 * q, k + 1, le_rfl, by omega, by omega, ?_⟩
      rw [skip ticks _ _ (by omega), SubstExpr.eval_cond_zero_add,
        skip (2 ^ k) _ _ (by omega), SubstExpr.eval_cond_zero_add,
        SubstExpr.eval_cond_add (by omega),
        show 1 + R * (2 * q - ticks - 2 ^ k) = 1 + 0 + R * (2 * q - ticks - 2 ^ k) from rfl,
        SubstExpr.eval_cond_add (by omega)]
      rfl
  | true =>
    -- A query or padding row has a true marker. Otherwise the second source index is positive.
    by_cases hq : 2 * q < ticks
    · refine ⟨2 * q, k + 0, le_rfl, by omega, by omega, ?_⟩
      rw [SubstExpr.eval_cond_zero_of_lt (before hq (by omega)),
        SubstExpr.eval_cond_add (by omega), SubstExpr.eval_cond_of_lt (by omega)]
      rfl
    by_cases hp : ticks + 2 ^ k ≤ 2 * q + 1
    · refine ⟨2 * q + 1, k + 0, by omega, by omega, by omega, ?_⟩
      rw [skip ticks _ _ (by omega), SubstExpr.eval_cond_zero_add,
        skip (2 ^ k) _ _ (by omega), SubstExpr.eval_cond_zero_add,
        SubstExpr.eval_cond_add (by omega), SubstExpr.eval_cond_of_lt (by omega)]
      rfl
    · set s := 2 * q + 1 - ticks
      have hsPos : 0 < s := by omega
      have hsLt : s < 2 ^ k := by omega
      set bit := Nat.log 2 s
      have hbitLt : bit < k := Nat.log_lt_of_lt_pow (by omega) hsLt
      have htest : s.testBit bit = true := by
        simpa [bit, Nat.log2_eq_log_two] using Nat.testBit_log2 hsPos.ne'
      refine ⟨2 * q + 1, bit, by omega, by omega, by omega, ?_⟩
      rw [skip ticks _ _ (by omega), SubstExpr.eval_cond_zero_add,
        SubstExpr.eval_cond_zero_of_lt (before hsLt (by omega)), SubstExpr.eval_cond_of_lt hbitLt,
        SubstExpr.eval_bitLsb, eval_digits_add_mul (by omega), eval_digits_add_mul (by omega)]
      simp only [eval_affine, one_mul, zero_mul, Nat.add_zero, Nat.zero_add, htest]

theorem buildCompactLookupRaw_extends (s : DagState) (w ticks : ℕ) (L : ClockLeaves) :
    s.Extends (s.buildCompactLookupRaw w ticks L).1 := by
  dsimp only [DagState.buildCompactLookupRaw]
  exact (DagState.push_extends _ _).trans ((buildRouteValues_extends _ _ _ _).trans
    ((DagState.push_extends _ _).trans ((DagState.push_extends _ _).trans
      (DagState.push_extends _ _))))

theorem buildCompactLookupRaw_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget w ticks : ℕ} {L : ClockLeaves} {st : DagState}
    (hbg : 1 ≤ budget) (hticks : 1 ≤ ticks)
    (hIn : (st.buildCompactLookupRaw w ticks L).1.InDag D) :
    let idx := (st.buildCompactLookupRaw w ticks L).2
    let k := pcBits L.progLen
    let v := 5 + (w + (w + w))
    let R := k + 1 + v
    let d := batchLookupCircuit.depth ticks k
    AllGatesTrue D idx ∧ OutPreBound D K idx 1 ∧
      ArgPrevOk D K budget idx (R * (10 * d * d + 58 * d + 4 * v + 19) + 5) := by
  dsimp only [DagState.buildCompactLookupRaw] at hIn ⊢
  set k := pcBits L.progLen
  set v := 5 + (w + (w + w))
  set R := k + 1 + v
  set d := batchLookupCircuit.depth ticks k
  have hd : 1 ≤ d := by
    change 1 ≤ Nat.clog 2 (ticks + 2 ^ k)
    have h2 : 1 < ticks + 2 ^ k := by have := Nat.two_pow_pos k; omega
    exact (Nat.lt_clog_iff_pow_lt (by decide)).2 (by simpa using h2)
  set expr := compactLookupSubstExprRaw w ticks L.progLen L.opcodes L.argsA L.argsB L.argsC
  rcases hr1 : st.push (.subst (ticks * k) (arity d * R) expr) with ⟨s1, sub⟩
  rcases hr2 : s1.buildRouteValues k d v with ⟨s2, rt⟩
  rcases hr3 : s2.push (.comp (ticks * k) rt sub) with ⟨s3, inner⟩
  rcases hr4 : s3.push (.wire (arity d * v) (ticks * v) idE) with ⟨s4, outw⟩
  rcases hr5 : s4.push (.comp (ticks * k) outw inner) with ⟨s5, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hIn ⊢
  obtain ⟨hIn2, h3x, h4x, h5x⟩ := dag_pushes hIn [hr3, hr4, hr5]
  have hIn1 : s1.InDag D := (buildRouteValues_extends ..).inDag (by rw [hr2]; exact hIn2)
  obtain ⟨-, h1x⟩ := hIn1.of_push hr1
  have hAGrt : AllGatesTrue D rt := by
    have h := buildRouteValues_allGates hD hB hK hd (by rw [hr2]; exact hIn2); rwa [hr2] at h
  have hAGin : AllGatesTrue D inner := allGates_comp_left hD h3x hAGrt
  have hAGidx : AllGatesTrue D idx := allGates_comp_right hD h5x hAGin
  have hRV := buildRouteValues_invariants hD hB hK (budget := budget) (by rw [hr2]; exact hIn2)
  rw [hr2] at hRV
  have hPreIn : OutPreBound D K inner 1 := outPreBound_comp_allGates hD h3x hAGrt hRV.1
  have hPreW : OutPreBound D K outw 1 := by
    simpa [WireExpr.fanout] using outPreBound_wire (K := K) h4x (by simp [WireExpr.Nondeg])
  have hPreIdx : OutPreBound D K idx 1 := by simpa using outPreBound_comp hD h5x hPreIn hPreW
  have hRVpred := buildRouteValues_argPrevPred hD hB hK hd (by rw [hr2]; exact hIn2)
  rw [hr2] at hRVpred
  have hArgIn : ArgPrevOk D K budget inner (R * (10 * d * d + 58 * d + 4 * v + 19) + 2) := by
    refine argPrevOk_subst_all_hits hD hB hK (B := R) h3x h1x
      (nondeg_compactLookupSubstExprRaw w ticks L.progLen L.opcodes L.argsA L.argsB L.argsC)
      hRV.2 (fanout_compactLookupSubstExprRaw w ticks L.progLen L.opcodes L.argsA L.argsB L.argsC)
      (by omega) hd hbg hRVpred ?_
    exact fun b q hq => compactLookupSubstExprRaw_row_hit w ticks L.progLen
      L.opcodes L.argsA L.argsB L.argsC b q hq hd
  have hArgW : ArgPrevOk D K budget outw 1 := argPrevOk_wire h4x
  have hArgIdx : ArgPrevOk D K budget idx (R * (10 * d * d + 58 * d + 4 * v + 19) + 5) :=
    (argPrevOk_comp_outPre hD hB hK h5x hPreIn hArgIn hArgW hArgW.toInput).mono (by omega)
  exact ⟨hAGidx, hPreIdx, hArgIdx⟩

/-! ### Sites #2 & #6: `buildAdviceTraceCheckSlice` and `buildAdviceTraceCheck` (`budget ≥ 1`) -/

private theorem fanout_recordExpr (d a w : ℕ) :
    (DagWires.recordExpr d a w).fanout ≤ 4 * ((a + d) + ((a + (w + w)) + 1)) := by
  simp only [DagWires.recordExpr, SubstExpr.fanout, WireExpr.fanout]
  split_ifs <;> omega

private theorem fanout_advicePrefixSliceExpr (a w Z adviceLen base : ℕ)
    (addrsSlice valsSlice : List ℕ) :
    (DagWires.advicePrefixSliceExpr a w Z adviceLen base addrsSlice valsSlice).fanout ≤ 1 := by
  simp [DagWires.advicePrefixSliceExpr, SubstExpr.fanout, WireExpr.fanout]

private theorem fanout_adviceSubstSliceExpr (a w adviceLen n base : ℕ)
    (addrsSlice valsSlice : List ℕ) :
    let d := Nat.clog 2 (adviceLen + n)
    (DagWires.adviceSubstSliceExpr a w adviceLen n base addrsSlice valsSlice).fanout ≤
      4 * ((a + d) + ((a + (w + w)) + 1)) := by
  dsimp only
  unfold DagWires.adviceSubstSliceExpr
  simp only [SubstExpr.fanout]
  have h1 := fanout_recordExpr (Nat.clog 2 (adviceLen + n)) a w
  have h2 := fanout_advicePrefixSliceExpr a w
    (2 ^ Nat.clog 2 (adviceLen + n) - (adviceLen + n)) adviceLen base addrsSlice valsSlice
  have := Nat.mul_le_mul h2 h1
  omega

/-- The low bit of each record number supplies both constants in every two-record leaf.
The witness slot depends only on the leaf and the bit, so it works across advice slices. -/
theorem adviceSubstSliceExpr_leaf_const {a w adviceLen n : ℕ}
    (hd : 1 ≤ Nat.clog 2 (adviceLen + n)) (b : Bool) (q : ℕ) :
    let d := Nat.clog 2 (adviceLen + n)
    let RW := (a + d) + ((a + (w + w)) + 1)
    ∃ u, 2 * q * RW ≤ u ∧ u < (2 * q + 2) * RW ∧
      ∀ base addrs vals, (DagWires.adviceSubstSliceExpr a w adviceLen n base addrs vals).eval u =
        .inr b := by
  dsimp only
  set d := Nat.clog 2 (adviceLen + n)
  set RW := (a + d) + ((a + (w + w)) + 1)
  let row := 2 * q + b.toNat
  refine ⟨a + (d - 1) + RW * row, ?_, ?_, ?_⟩
  · rw [Nat.mul_comm RW]
    exact (Nat.mul_le_mul_right RW (Nat.le_add_right _ _)).trans (Nat.le_add_left ..)
  · have hrow : row + 1 ≤ 2 * q + 2 := Nat.add_le_add_right
      (Nat.add_le_add_left (Bool.toNat_le b) _) _
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right RW hrow)
    rw [Nat.succ_mul, Nat.mul_comm RW, Nat.add_comm (row * RW)]
    omega
  · intro base addrs vals
    unfold DagWires.adviceSubstSliceExpr
    dsimp only
    rw [SubstExpr.eval_bind, show Nat.clog 2 (adviceLen + n) = d from rfl]
    unfold DagWires.recordExpr
    dsimp only
    rw [SubstExpr.eval_cond_add (by omega), SubstExpr.eval_cond_of_lt (by omega),
      SubstExpr.eval_bit, eval_digits_add_mul (by omega), eval_digits_add_mul (by omega)]
    cases b <;> simp [eval_affine, row, Nat.testBit_zero]

/-- State after building a check together with its input slice. -/
abbrev sliceState (result : (DagState × ℕ) × ℕ) : DagState := result.1.1

/-- Root of the check, distinct from the auxiliary input slice. -/
abbrev sliceRoot (result : (DagState × ℕ) × ℕ) : ℕ := result.1.2

theorem buildAdviceTraceCheckSlice_extends (s : DagState) (a w n adviceLen base : ℕ)
    (addrsSlice valsSlice : List ℕ) :
    s.Extends
      (sliceState (s.buildAdviceTraceCheckSlice a w n adviceLen base addrsSlice valsSlice)) := by
  dsimp only [DagState.buildAdviceTraceCheckSlice]
  exact (DagState.push_extends _ _).trans ((buildTraceCheck_extends _ _ _ _).trans
    (DagState.push_extends _ _))

theorem buildAdviceTraceCheckSlice_invariants {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget a w n adviceLen base : ℕ}
    {addrsSlice valsSlice : List ℕ} {st : DagState}
    (hbg : 1 ≤ budget) (hd : 1 ≤ Nat.clog 2 (adviceLen + n))
    (hIn : (sliceState (st.buildAdviceTraceCheckSlice a w n adviceLen base
      addrsSlice valsSlice)).InDag D) :
    let idx := sliceRoot (st.buildAdviceTraceCheckSlice a w n adviceLen base
      addrsSlice valsSlice)
    let d := Nat.clog 2 (adviceLen + n)
    let RW := (a + d) + ((a + (w + w)) + 1)
    AllGatesTrue D idx ∧ OutPreBound D K idx 1 ∧
      ArgPrevOk D K budget idx (4 * RW * (49 * d + 80) + 2) := by
  dsimp only [DagState.buildAdviceTraceCheckSlice] at hIn ⊢
  set d := Nat.clog 2 (adviceLen + n)
  set inp := n * ((a + w) + 1)
  set RW := (a + d) + ((a + (w + w)) + 1)
  set mid := arity d * RW
  set expr := DagWires.adviceSubstSliceExpr a w adviceLen n base addrsSlice valsSlice
  rcases hr1 : st.push (.subst inp mid expr) with ⟨s1, sub⟩
  rcases hr2 : s1.buildTraceCheck d a w with ⟨s2, tc⟩
  rcases hr3 : s2.push (.comp inp tc sub) with ⟨s3, idx⟩
  simp only [hr1, hr2, hr3] at hIn ⊢
  obtain ⟨hIn2, h3x⟩ := hIn.of_push hr3
  have hIn1 : s1.InDag D := (buildTraceCheck_extends ..).inDag (by rw [hr2]; exact hIn2)
  obtain ⟨-, h1x⟩ := hIn1.of_push hr1
  have hAGtc : AllGatesTrue D tc := by
    have h := buildTraceCheck_allGates hD hB hK hd (by rw [hr2]; exact hIn2); rwa [hr2] at h
  have hAGidx : AllGatesTrue D idx := allGates_comp_left hD h3x hAGtc
  have hTC := buildTraceCheck_invariants hD hB hK (budget := budget) (by rw [hr2]; exact hIn2)
  rw [hr2] at hTC
  have hPreIdx : OutPreBound D K idx 1 := outPreBound_comp_allGates hD h3x hAGtc hTC.1
  have hTCpred := buildTraceCheck_argPrevPred hD hB hK hd (by rw [hr2]; exact hIn2)
  rw [hr2] at hTCpred
  have hArgIdx : ArgPrevOk D K budget idx (4 * RW * (49 * d + 80) + 2) := by
    refine argPrevOk_subst_all_hits hD hB hK h3x h1x
      (DagWires.nondeg_adviceSubstSliceExpr a w adviceLen n base addrsSlice valsSlice)
      hTC.2 (fanout_adviceSubstSliceExpr a w adviceLen n base addrsSlice valsSlice)
      (by omega) hd hbg hTCpred ?_
    intro b q _
    obtain ⟨u, hu1, hu2, hev⟩ := adviceSubstSliceExpr_leaf_const (a := a) (w := w) hd b q
    exact ⟨u, hu1, hu2, hev base addrsSlice valsSlice⟩
  exact ⟨hAGidx, hPreIdx, hArgIdx⟩

theorem buildAdviceTraceCheck_extends (s : DagState) {a w : ℕ} (n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) :
    s.Extends (s.buildAdviceTraceCheck n advice).1 := by
  have hfull := DagState.buildAdviceTraceCheckSlice_full (s := s) n advice
  rw [← hfull]
  exact buildAdviceTraceCheckSlice_extends s a w n advice.length 0 _ _

theorem buildAdviceTraceCheck_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget a w n : ℕ}
    {advice : List (Fin (2 ^ a) × Fin (2 ^ w))} {st : DagState}
    (hbg : 1 ≤ budget) (hd : 1 ≤ Nat.clog 2 (advice.length + n))
    (hIn : (st.buildAdviceTraceCheck n advice).1.InDag D) :
    let idx := (st.buildAdviceTraceCheck n advice).2
    let d := Nat.clog 2 (advice.length + n)
    let RW := (a + d) + ((a + (w + w)) + 1)
    AllGatesTrue D idx ∧ OutPreBound D K idx 1 ∧
      ArgPrevOk D K budget idx (4 * RW * (49 * d + 80) + 2) := by
  have hfull := DagState.buildAdviceTraceCheckSlice_full (s := st) n advice
  rw [← hfull] at hIn ⊢
  exact buildAdviceTraceCheckSlice_invariants hD hB hK hbg hd hIn

/-! ### Sites #4 & #5: `buildAugmentedReadCheck` and `buildAugmentedWriterCheck` (`budget ≥ 2`) -/

/-- An input image can be nonempty only when the requested interval is
nonempty. In that case the whole image lies in `[lower, upper)`. -/
private def ImageBounds (lo hi lower upper : ℕ) (r : ℕ × ℕ) : Prop :=
  r.1 < r.2 → lo < hi ∧ lower ≤ r.1 ∧ r.2 ≤ upper

private theorem ImageBounds.union {lo hi lower left right : ℕ} {x y : ℕ × ℕ}
    (hx : ImageBounds lo hi lower left x) (hy : ImageBounds lo hi lower right y) :
    ImageBounds lo hi lower (max left right) (intervalUnion x y) := by
  unfold ImageBounds at *
  unfold intervalUnion
  split_ifs <;> omega

private theorem ImageBounds.shift {lo hi lower upper : ℕ} {x : ℕ × ℕ}
    (hx : ImageBounds lo hi lower upper x) (c : ℕ) :
    ImageBounds lo hi lower (c + upper) (shiftInterval c x) := by
  unfold ImageBounds at *
  unfold shiftInterval
  split <;> omega

private theorem recordExpr_inputImage_bounds (d a w m lo hi : ℕ) :
    let RW := (a + d) + ((a + (w + w)) + 1)
    let raw := (a + w) + 1
    ImageBounds lo hi (((lo - (2 + a + RW)) / raw) * RW)
      ((a + d + 1 + a) + ((hi + raw - 1) / raw) * RW)
      ((DagWires.recordExpr d a w).inputImage m lo hi) := by
  intro RW raw
  set lower := ((lo - (2 + a + RW)) / raw) * RW
  set upper := ((hi + raw - 1) / raw) * RW
  have hdig (b : ℕ) (loE : WireExpr) (hb : b ≤ 1 + a) (hrb : loE.rangeBound RW ≤ RW + 1) :
      ImageBounds lo hi lower upper ((digits RW (affine raw b) loE).inputImage m lo hi) := by
    have hne : ¬ (RW = 0 ∨ raw = 0) := by omega
    simp only [ImageBounds, WireExpr.inputImage, hne, ↓reduceIte]
    split_ifs
    · omega
    · omega
    · intro _
      exact ⟨by omega, Nat.mul_le_mul_right RW (Nat.div_le_div_right (by omega)),
        (Nat.min_le_right _ _).trans
          (Nat.mul_le_mul_right RW (Nat.div_le_div_right (by omega)))⟩
  have addr := hdig 1 idE (by omega) (by simp [WireExpr.rangeBound])
  have flag := hdig 0 (affine 0 0) (by omega) (by simp [WireExpr.rangeBound])
  have value := hdig (1 + a) idE le_rfl (by simp [WireExpr.rangeBound])
  have empty : ImageBounds lo hi lower upper (0, 0) := fun h => absurd h (Nat.lt_irrefl _)
  have hRW' : RW = (RW - 1) + 1 := by omega
  have hcond_step : ∀ (c : ℕ) (loE hiE : SubstExpr),
      SubstExpr.inputImage (.cond RW c loE hiE) m lo hi =
        intervalUnion (loE.inputImage m lo hi) (shiftInterval c (hiE.inputImage m lo hi)) := by
    intro c loE hiE
    conv_lhs => rw [hRW', SubstExpr.inputImage]
  have hrec : DagWires.recordExpr d a w =
      .cond RW a (.inp (digits RW (affine raw 1) idE))
        (.cond RW d (.bit (divE RW) (d - 1) (modE RW))
          (.cond RW 1 (.inp (digits RW (affine raw 0) (affine 0 0)))
            (.cond RW a (.inp (digits RW (affine raw 1) idE))
              (.cond RW w (.inp (digits RW (affine raw (1 + a)) idE))
                (.const false))))) := rfl
  rw [hrec, hcond_step, hcond_step, hcond_step, hcond_step, hcond_step]
  simp only [SubstExpr.inputImage]
  rw [show shiftInterval w (0, 0) = (0, 0) by simp [shiftInterval]]
  have payload := flag.union ((addr.union ((value.union empty).shift a)).shift 1)
  have recBounds := addr.union ((empty.union (payload.shift d)).shift a)
  intro h
  obtain ⟨hne, hlo, hhi⟩ := recBounds h
  exact ⟨hne, hlo, by omega⟩

private theorem advicePrefixExpr_nil_inputImage (a w Z m lo hi : ℕ) :
    let raw := (a + w) + 1
    let r := (DagWires.advicePrefixExpr a w Z [] []).inputImage m lo hi
    ImageBounds lo hi (Z * raw + lo) (Z * raw + hi) r := by
  dsimp only
  unfold DagWires.advicePrefixExpr
  simp only [List.length_nil, Nat.add_zero, SubstExpr.inputImage, shiftInterval, le_rfl,
    ↓reduceIte, intervalUnion, WireExpr.inputImage, Nat.one_ne_zero, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  unfold ImageBounds
  split_ifs <;> omega

private theorem adviceSubstExpr_nil_inputImage_bounds {a w n m lo hi : ℕ}
    (hle : 2 + a + ((a + Nat.clog 2 n) + ((a + (w + w)) + 1)) ≤ 5 * ((a + w) + 1)) :
    let d := Nat.clog 2 n
    let RW := (a + d) + ((a + (w + w)) + 1)
    let raw := (a + w) + 1
    let Z := 2 ^ d - n
    let r := (DagWires.adviceSubstExpr (a := a) (w := w) n []).inputImage m lo hi
    r.1 < r.2 →
      (Z + lo / raw - 5) * RW ≤ r.1 ∧ r.2 ≤ (Z + (hi + raw - 1) / raw + 1) * RW := by
  dsimp only
  set d := Nat.clog 2 n
  set RW := (a + d) + ((a + (w + w)) + 1)
  set raw := (a + w) + 1
  set Z := 2 ^ d - n
  have hraw : 0 < raw := by omega
  unfold DagWires.adviceSubstExpr
  simp only [List.length_nil, List.map_nil, Nat.zero_add, SubstExpr.inputImage]
  set r1 := (DagWires.advicePrefixExpr a w Z [] []).inputImage
    ((DagWires.recordExpr d a w).rangeBound m) lo hi
  intro hne
  obtain ⟨h₁, hl, hr⟩ := recordExpr_inputImage_bounds d a w m r1.1 r1.2 hne
  obtain ⟨_, hlo, hhi⟩ := advicePrefixExpr_nil_inputImage a w Z
    ((DagWires.recordExpr d a w).rangeBound m) lo hi h₁
  change r1.2 ≤ Z * raw + hi at hhi
  constructor
  · refine (Nat.mul_le_mul_right RW ((Nat.le_div_iff_mul_le hraw).2 ?_)).trans hl
    have hmul : (Z + lo / raw) * raw ≤ r1.1 := by
      rw [Nat.add_mul]
      exact (Nat.add_le_add_left (Nat.div_mul_le_self lo raw) _).trans hlo
    rw [Nat.sub_mul]
    omega
  · have hdiv : (r1.2 + raw - 1) / raw ≤ Z + (hi + raw - 1) / raw := by
      rw [← Nat.mul_add_div hraw]
      exact Nat.div_le_div_right (by rw [Nat.mul_comm raw]; omega)
    refine hr.trans ?_
    rw [Nat.succ_mul, Nat.add_comm _ RW]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right RW hdiv)

private theorem readTraceExpr_constSupport_bounds (a w u n base : ℕ) (b : Bool) :
    let raw := (a + (w + 1)) + 1
    let r := (DagWires.readTraceExpr a w u base).constSupport ((u + n) * raw) b
    (r.2 ≤ r.1 ∨ u * raw ≤ r.1) ∧ (r.2 ≤ r.1 ∨ r.2 ≤ (u + n) * raw) := by
  dsimp only
  set raw := (a + (w + 1)) + 1
  have hcond : ∀ (c m' : ℕ) (lo hi : SubstExpr) (b' : Bool),
      SubstExpr.constSupport (.cond raw c lo hi) m' b' = (0, m') := by
    intro c m' lo hi b'
    have hraw : raw = (raw - 1) + 1 := by omega
    rw [hraw, SubstExpr.constSupport]
  have hrt : DagWires.readTraceExpr a w u base =
      .cond 0 (u * raw) (.inp idE)
        (.cond raw 1 (.const false)
          (.cond raw a (.bit (digits raw (affine 1 base) (affine 0 0)) (a - 1) (modE raw))
            (.cond raw w (.const false)
              (.inp (digits raw (affine 1 (u * raw)) (affine 0 0)))))) := rfl
  rw [hrt, SubstExpr.constSupport, hcond]
  have h1 : SubstExpr.constSupport (.inp idE) (min (u * raw) ((u + n) * raw)) b = (0, 0) := rfl
  rw [h1]
  simp only [intervalUnion, shiftInterval, le_rfl, ↓reduceIte]
  split_ifs with h0
  · exact ⟨Or.inl le_rfl, Or.inl le_rfl⟩
  · have hmul : (u + n) * raw = u * raw + n * raw := Nat.add_mul u n raw
    exact ⟨Or.inr (by omega), Or.inr (by omega)⟩

private theorem readTraceExpr_row_hit {a w u n base : ℕ}
    (hbasePos : 0 < base) (hbaseLt : base + n ≤ 2 ^ a) (b : Bool) :
    let raw := (a + (w + 1)) + 1
    ∀ j < n, ∃ col < raw,
      (DagWires.readTraceExpr a w u base).eval ((u + j) * raw + col) = .inr b ∧
      (col = 0 ∨ (1 ≤ col ∧ col < 1 + a)) := by
  dsimp only
  set raw := (a + (w + 1)) + 1
  intro j hj
  cases b with
  | false =>
    refine ⟨0, by omega, ?_, Or.inl rfl⟩
    unfold DagWires.readTraceExpr; dsimp only
    rw [show (u + j) * raw + 0 = u * raw + j * raw by rw [Nat.add_mul]; omega,
      SubstExpr.eval_cond_zero_add]
    have hre : j * raw = 0 + raw * j := by ring
    rw [hre, SubstExpr.eval_cond_of_lt (by omega)]
    rfl
  | true =>
    have hvalPos : 0 < base + j := by omega
    have hvalLt : base + j < 2 ^ a := by omega
    set bit := Nat.log 2 (base + j)
    have hbitLt : bit < a := Nat.log_lt_of_lt_pow (by omega) hvalLt
    have htest : (base + j).testBit bit = true := by
      simpa [bit, Nat.log2_eq_log_two] using Nat.testBit_log2 hvalPos.ne'
    set s := a - 1 - bit
    have hsLt : s < a := by omega
    refine ⟨1 + s, by omega, ?_, Or.inr ⟨by omega, by omega⟩⟩
    unfold DagWires.readTraceExpr; dsimp only
    rw [show (u + j) * raw + (1 + s) = u * raw + (1 + s + raw * j) by rw [Nat.add_mul]; ring,
      SubstExpr.eval_cond_zero_add, SubstExpr.eval_cond_add (by omega),
      SubstExpr.eval_cond_of_lt hsLt, SubstExpr.eval_bit,
      eval_digits_add_mul (by omega), eval_digits_add_mul (by omega)]
    simp [eval_affine, Nat.add_comm j base, show a - 1 - s = bit by omega, htest]

private theorem recordExpr_reads_raw_col (d a w row col : ℕ)
    (hcol : col = 0 ∨ (1 ≤ col ∧ col < 1 + a)) :
    let RW := (a + d) + ((a + (w + w)) + 1)
    let raw := (a + w) + 1
    ∃ rcol < RW, (DagWires.recordExpr d a w).eval (row * RW + rcol) = .inl (row * raw + col) := by
  dsimp only
  set RW := (a + d) + ((a + (w + w)) + 1)
  set raw := (a + w) + 1
  rcases hcol with rfl | ⟨h1, h2⟩
  · refine ⟨a + d, by omega, ?_⟩
    unfold DagWires.recordExpr; dsimp only
    rw [show row * RW + (a + d) = a + d + RW * row by ring,
      SubstExpr.eval_cond_add (by omega),
      show d + RW * row = d + 0 + RW * row by ring,
      SubstExpr.eval_cond_add (by omega),
      SubstExpr.eval_cond_of_lt (by omega), SubstExpr.eval_inp,
      eval_digits_add_mul (by omega)]
    simp only [eval_affine, Sum.inl.injEq]; ring
  · refine ⟨col - 1, by omega, ?_⟩
    unfold DagWires.recordExpr; dsimp only
    rw [show row * RW + (col - 1) = (col - 1) + RW * row by ring,
      SubstExpr.eval_cond_of_lt (by omega), SubstExpr.eval_inp,
      eval_digits_add_mul (by omega)]
    simp only [WireExpr.eval, Sum.inl.injEq]
    have hmul : (a + w + 1) * row = row * raw := by dsimp only [raw]; ring
    omega

private theorem advicePrefixExpr_nil_eval_live (a w Z idx : ℕ) :
    let raw := (a + w) + 1
    (DagWires.advicePrefixExpr a w Z [] []).eval (Z * raw + idx) = .inl idx := by
  dsimp only
  unfold DagWires.advicePrefixExpr
  simp only [List.length_nil, Nat.add_zero]
  rw [SubstExpr.eval_cond_zero_add]
  simp [SubstExpr.eval_inp, eval_affine]

/-- At either constant gate, the DAG support bound reduces to the expression's
constant-support bound. -/
private theorem subst_const_support {D : AugDag} {K : DagCache} {i n m wire fuel : ℕ}
    {ρ : SubstExpr} (hx : D.nodes[i]? = some (.subst n m ρ))
    (hf : 0 < fuel) (hw : n ≤ wire) (hw' : wire < n + 2) :
    D.outSupportDesc K fuel i wire = ρ.constSupport m (decide (wire = n + 1)) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    have : wire = n ∨ wire = n + 1 := by omega
    rcases this with rfl | rfl <;> simp [outSupportDesc, hx]

/-- For a contiguous range of raw rows, it suffices to hit one address or
flag column per row. The empty advice prefix only shifts the live records.
The image can overshoot by five rows on the left and one on the right,
so at most three extra comparator leaves on either side need a budget. -/
private theorem search_advice_rows {D : AugDag} (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded) {K : DagCache} (hK : K.Valid D) {st st' : DagState}
    {a w n idx start stop fuel budget wire lim : ℕ} {steps : List PredStep} {sup : ℕ × ℕ}
    (build : st.buildAdviceTraceCheck (a := a) (w := w) n [] = (st', idx))
    (hIn : st'.InDag D) (hd : 1 ≤ Nat.clog 2 n)
    (hRW : 2 + a + ((a + Nat.clog 2 n) + ((a + (w + w)) + 1)) ≤ 5 * ((a + w) + 1))
    (hbg : 3 ≤ budget) (hf : idx < fuel) (hfn : fuel ≤ D.nodes.length) (hend : stop ≤ n)
    (bounds : sup.1 < sup.2 → start * (a + w + 1) ≤ sup.1 ∧ sup.2 ≤ stop * (a + w + 1))
    (rows : let raw := a + w + 1
      ∀ j, start ≤ j → j < stop → ∃ col < raw, (col = 0 ∨ (1 ≤ col ∧ col < 1 + a)) ∧
        sup.1 ≤ j * raw + col ∧ j * raw + col < sup.2 ∧
        D.evalPred K D.nodes.length steps wire (j * raw + col) = true) :
    D.argPrevPredDesc K D.allGates D.nodes.length fuel budget idx steps wire
      sup.1 sup.2 lim ≠ .unknown := by
  set d := Nat.clog 2 n
  set raw := a + w + 1
  set RW := (a + d) + ((a + (w + w)) + 1)
  set Z := 2 ^ d - n
  have h2d := mul_pow_sub_one (Nat.ne_of_gt hd) (2 : ℕ)
  have hpow : n ≤ 2 ^ d := Nat.le_pow_clog (by decide) _
  simp only [DagState.buildAdviceTraceCheck, List.length_nil, Nat.zero_add] at build
  rcases hs : st.push (.subst (n * raw) (arity d * RW)
      (DagWires.adviceSubstExpr (a := a) (w := w) n [])) with ⟨s₁, sub⟩
  rcases ht : s₁.buildTraceCheck d a w with ⟨s₂, tc⟩
  rw [hs, ht] at build
  dsimp only at build
  obtain ⟨h₂, hcomp⟩ := hIn.of_push build
  have htIn : (s₁.buildTraceCheck d a w).1.InDag D := by rw [ht]; exact h₂
  obtain ⟨-, hsub⟩ := ((buildTraceCheck_extends ..).inDag htIn).of_push hs
  have search := buildTraceCheck_argPrevPred hD hB hK hd htIn
  rw [ht] at search
  refine search_comp_subst hD hK hcomp hsub (Nat.mul_pos (by simp) (by omega)) hf ?_
  intro hne htc img
  by_cases hemp : img.2 ≤ img.1
  · rcases h : fuel - 1 with _ | f
    · omega
    · simp [argPrevPredDesc, hemp]
  obtain ⟨hlo, hhi⟩ := bounds hne
  have hlt : start < stop := Nat.lt_of_mul_lt_mul_right ((hlo.trans_lt hne).trans_le hhi)
  -- Cover the pairs of rows intersecting the specified interval.
  set first := (Z + start) / 2
  set last := (Z + stop + 1) / 2
  refine search (fuel - 1) budget _ wire img.1 img.2 lim first last htc (by omega)
    (by omega) (by omega) ?_ ?_
  · intro q hq₁ hq₂
    let row := max (Z + start) (2 * q)
    let j := row - Z
    have hrow : 2 * q ≤ row ∧ row < 2 * q + 2 := by omega
    have hj : start ≤ j ∧ j < stop := by omega
    obtain ⟨col, _, hflag, hit⟩ := rows j hj.1 hj.2
    obtain ⟨rcol, hrcol, hev⟩ := recordExpr_reads_raw_col d a w row col hflag
    have hrowEq : row * raw + col = Z * raw + (j * raw + col) := by
      rw [show row = Z + j by omega, Nat.add_mul, Nat.add_assoc]
    have hadv : (DagWires.adviceSubstExpr (a := a) (w := w) n []).eval (row * RW + rcol) =
        .inl (j * raw + col) := by
      simp only [DagWires.adviceSubstExpr, List.length_nil, List.map_nil, Nat.zero_add,
        SubstExpr.eval_bind]
      rw [show Nat.clog 2 n = d from rfl, hev]
      dsimp only [Sum.elim_inl]
      rw [show a + w + 1 = raw from rfl, hrowEq]
      exact advicePrefixExpr_nil_eval_live a w Z _
    have hv : row * RW + rcol < (2 * q + 2) * RW :=
      (Nat.add_lt_add_left hrcol _).trans_le (by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ hrow.2)
    have hp : row * RW + rcol < arity d * RW :=
      lt_traceWidth_of_lt_leaf_end hd (by omega) hv
    have hu := hit.2.1.trans_le (hhi.trans (Nat.mul_le_mul_right raw hend))
    exact ⟨_, (Nat.mul_le_mul_right RW hrow.1).trans (Nat.le_add_right _ _), hv,
      subst_input_hit hD hK hsub hp hadv hu (sup := sup) hit⟩
  · have himg : img = (DagWires.adviceSubstExpr (a := a) (w := w) n []).inputImage
        (arity d * RW) sup.1 sup.2 := by simp [img, childSupportImage, hsub, d, RW]
    have support := adviceSubstExpr_nil_inputImage_bounds (a := a) (w := w)
      (n := n) (m := arity d * RW) (lo := sup.1) (hi := sup.2) hRW
    dsimp only at support
    rw [← himg] at support
    specialize support (lt_of_not_ge hemp)
    have hdivLo := (Nat.le_div_iff_mul_le (show 0 < raw by omega)).2 hlo
    have hdivHi : (sup.2 + raw - 1) / raw < stop + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]
      omega
    have left := (Nat.mul_le_mul_right RW
      (show Z + start - 5 ≤ Z + sup.1 / raw - 5 by omega)).trans support.1
    have right := support.2.trans (Nat.mul_le_mul_right RW
      (show Z + (sup.2 + raw - 1) / raw + 1 ≤ Z + stop + 1 by omega))
    have hl := leafOverlapCount_le_of_lo_ge (hi := img.2) (qHi := first) left
    have hr := leafOverlapCount_le_of_hi_le (lo := img.1) (qLo := last)
      (qHi := 2 ^ (d - 1)) right
    change max 1 (max (leafOverlapCount RW img.1 img.2 0 first)
      (leafOverlapCount RW img.1 img.2 last (2 ^ (d - 1)))) ≤ budget
    omega

private theorem fanout_readTraceExpr (a w u base : ℕ) :
    (DagWires.readTraceExpr a w u base).fanout ≤ 1 + ((a + (w + 1)) + 1) := by
  simp [DagWires.readTraceExpr, SubstExpr.fanout, WireExpr.fanout]

theorem buildAugmentedReadCheck_extends (s : DagState) {a w : ℕ} (u n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (base : ℕ) :
    s.Extends (s.buildAugmentedReadCheck u n advice base).1 := by
  dsimp only [DagState.buildAugmentedReadCheck]
  exact (DagState.push_extends _ _).trans ((buildAdviceTraceCheck_extends _ _ _).trans
    (DagState.push_extends _ _))

theorem buildAugmentedReadCheck_nil_invariants {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget a w u n base : ℕ} {st : DagState}
    (hbg : 3 ≤ budget) (hd : 1 ≤ Nat.clog 2 (u + n))
    (hbasePos : 0 < base) (hbaseLt : base + n ≤ 2 ^ a)
    (hRW : 2 + a + ((a + Nat.clog 2 (u + n)) + ((a + ((w + 1) + (w + 1))) + 1)) ≤
      5 * ((a + (w + 1)) + 1))
    (hIn : (st.buildAugmentedReadCheck (a := a) (w := w) u n [] base).1.InDag D) :
    let idx := (st.buildAugmentedReadCheck (a := a) (w := w) u n [] base).2
    let d := Nat.clog 2 (u + n)
    let raw := (a + (w + 1)) + 1
    let RW := (a + d) + ((a + ((w + 1) + (w + 1))) + 1)
    AllGatesTrue D idx ∧ OutPreBound D K idx 1 ∧
      ArgPrevOk D K budget idx ((1 + raw) * (4 * RW * (49 * d + 80) + 2) + 2) := by
  dsimp only [DagState.buildAugmentedReadCheck] at hIn ⊢
  set raw := (a + (w + 1)) + 1
  set inp := u * raw + n
  set mid := (u + n) * raw
  set d := Nat.clog 2 (u + n)
  set RW := (a + d) + ((a + ((w + 1) + (w + 1))) + 1)
  rcases hr1 : st.push (.subst inp mid (DagWires.readTraceExpr a w u base)) with ⟨s1, subR⟩
  rcases hr2 : s1.buildAdviceTraceCheck (a := a) (w := w + 1) (u + n) [] with ⟨s2, atc⟩
  rcases hr3 : s2.push (.comp inp atc subR) with ⟨s3, idx⟩
  simp only [hr1, hr2, hr3] at hIn ⊢
  obtain ⟨hIn2, h3x⟩ := hIn.of_push hr3
  have hIn1 : s1.InDag D := (buildAdviceTraceCheck_extends ..).inDag (by rw [hr2]; exact hIn2)
  obtain ⟨-, h1x⟩ := hIn1.of_push hr1
  have hATC := buildAdviceTraceCheck_invariants hD hB hK (budget := budget) (advice := [])
    (by omega) (by simpa using hd) (by rw [hr2]; exact hIn2)
  rw [hr2] at hATC
  simp only [List.length_nil, Nat.zero_add] at hATC
  have hAGidx : AllGatesTrue D idx := allGates_comp_left hD h3x hATC.1
  have hPreIdx : OutPreBound D K idx 1 := outPreBound_comp_allGates hD h3x hATC.1 hATC.2.1
  refine ⟨hAGidx, hPreIdx, argPrevOk_subst_bound hD hB hK h3x h1x
    (DagWires.nondeg_readTraceExpr a w u base) hATC.2.2
    (fanout_readTraceExpr a w u base) (by omega) ?_⟩
  intro fl wire lim hfl hfln hw1 hw2 sup
  refine search_advice_rows hD hB hK (start := u) (stop := u + n) (sup := sup) hr2 hIn2
    hd hRW hbg hfl hfln le_rfl ?_ ?_
  · intro hne
    have heq : sup = (DagWires.readTraceExpr a w u base).constSupport mid
        (decide (wire = inp + 1)) := subst_const_support h1x (by omega) hw1 hw2
    have h := readTraceExpr_constSupport_bounds a w u n base (decide (wire = inp + 1))
    dsimp only at h
    rw [← heq] at h
    exact ⟨h.1.resolve_left hne.not_ge, h.2.resolve_left hne.not_ge⟩
  · intro _ j hj hj'
    obtain ⟨col, hcol, hev, hflag⟩ := readTraceExpr_row_hit (u := u) (w := w)
      hbasePos hbaseLt (decide (wire = inp + 1)) (j - u) (by omega)
    rw [Nat.add_sub_of_le hj] at hev
    have hp : j * raw + col < mid := by
      have := Nat.mul_le_mul_right raw hj'
      rw [Nat.succ_mul] at this
      omega
    exact ⟨col, hcol, hflag, subst_const_hit hD hB hK h1x fl hw1 hw2 hp hev⟩

private theorem commandExpr_constSupport_bounds (a w d u n : ℕ) (srcE : WireExpr) (b : Bool) :
    let raw := (a + (w + 1)) + 1
    let r := (DagWires.commandExpr a w d u srcE).constSupport ((d + u) * raw + n) b
    r.2 ≤ r.1 ∨ r.2 ≤ d * raw := by
  dsimp only
  set raw := (a + (w + 1)) + 1
  have hcond : ∀ (c m' : ℕ) (lo hi : SubstExpr) (b' : Bool),
      SubstExpr.constSupport (.cond raw c lo hi) m' b' = (0, m') := by
    intro c m' lo hi b'
    have hraw : raw = (raw - 1) + 1 := by omega
    rw [hraw, SubstExpr.constSupport]
  have hce : DagWires.commandExpr a w d u srcE =
      .cond 0 ((d + u) * raw)
        (.cond 0 (d * raw)
          (.cond raw 1 (.const true)
            (.cond raw a (.bit (comp srcE (divE raw)) (a - 1) (modE raw))
              (.cond raw w (.const false) (.inp (divE raw)))))
          (.inp (shiftE d)))
        (.inp (shiftE (d + u * raw))) := rfl
  have h1 : SubstExpr.constSupport (.inp (shiftE (d + u * raw)))
      (((d + u) * raw + n) - (d + u) * raw) b = (0, 0) := rfl
  have h2 : SubstExpr.constSupport (.inp (shiftE d))
      (min ((d + u) * raw) ((d + u) * raw + n) - d * raw) b = (0, 0) := rfl
  rw [hce, SubstExpr.constSupport, h1, SubstExpr.constSupport, h2, hcond]
  simp only [shiftInterval, le_rfl, ↓reduceIte, intervalUnion]
  split_ifs <;> omega

private theorem readTraceExpr_inputImage_prefix {a w u base m lo hi : ℕ}
    (hhi : hi ≤ u * ((a + (w + 1)) + 1)) :
    let r := (DagWires.readTraceExpr a w u base).inputImage m lo hi
    r.2 ≤ r.1 ∨ r.2 ≤ hi := by
  dsimp only
  set raw := (a + (w + 1)) + 1
  have hcond : ∀ (c m' : ℕ) (loE hiE : SubstExpr),
      SubstExpr.inputImage (.cond raw c loE hiE) m' lo hi =
        intervalUnion (loE.inputImage m' lo hi) (shiftInterval c (hiE.inputImage m' lo hi)) := by
    intro c m' loE hiE
    have hraw : raw = (raw - 1) + 1 := by omega
    rw [hraw, SubstExpr.inputImage]
  have hrt : DagWires.readTraceExpr a w u base =
      .cond 0 (u * raw) (.inp idE)
        (.cond raw 1 (.const false)
          (.cond raw a (.bit (digits raw (affine 1 base) (affine 0 0)) (a - 1) (modE raw))
            (.cond raw w (.const false)
              (.inp (digits raw (affine 1 (u * raw)) (affine 0 0)))))) := rfl
  rw [hrt, SubstExpr.inputImage, hcond, hcond, hcond]
  have hdig : (digits raw (affine 1 (u * raw)) (affine 0 0)).inputImage (m - u * raw) lo hi =
      (0, 0) := by
    have hne : ¬ (raw = 0 ∨ 1 = 0) := by omega
    simp only [WireExpr.inputImage, hne, hhi, ↓reduceIte]
    split_ifs <;> rfl
  simp only [SubstExpr.inputImage]
  rw [hdig]
  simp only [shiftInterval, le_rfl, ↓reduceIte, intervalUnion, WireExpr.inputImage,
    Nat.one_ne_zero, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  split_ifs <;> omega

private theorem commandExpr_row_hit {a w d u : ℕ} {srcE : WireExpr}
    (ha : 1 ≤ a) (hsrcLt : ∀ j < d, srcE.eval j < 2 ^ (a - 1)) (b : Bool) :
    let raw := (a + (w + 1)) + 1
    ∀ j < d, ∃ col < raw,
      (DagWires.commandExpr a w d u srcE).eval (j * raw + col) = .inr b ∧
      (col = 0 ∨ (1 ≤ col ∧ col < 1 + a)) := by
  dsimp only
  set raw := (a + (w + 1)) + 1
  intro j hj
  have hlt1 : ∀ col < raw, j * raw + col < d * raw := fun col hcol => by
    have := Nat.mul_le_mul_right raw (show j + 1 ≤ d by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hlt2 : ∀ col < raw, j * raw + col < (d + u) * raw := fun col hcol =>
    (hlt1 col hcol).trans_le (Nat.mul_le_mul_right raw (Nat.le_add_right d u))
  cases b with
  | true =>
    refine ⟨0, by omega, ?_, Or.inl rfl⟩
    unfold DagWires.commandExpr; dsimp only
    rw [SubstExpr.eval_cond_zero_of_lt (hlt2 0 (by omega)),
      SubstExpr.eval_cond_zero_of_lt (hlt1 0 (by omega))]
    have hre : j * raw + 0 = 0 + raw * j := by ring
    rw [hre, SubstExpr.eval_cond_of_lt (by omega)]
    rfl
  | false =>
    refine ⟨1, by omega, ?_, Or.inr ⟨le_rfl, by omega⟩⟩
    unfold DagWires.commandExpr; dsimp only
    rw [SubstExpr.eval_cond_zero_of_lt (hlt2 1 (by omega)),
      SubstExpr.eval_cond_zero_of_lt (hlt1 1 (by omega))]
    have hre : j * raw + 1 = 1 + 0 + raw * j := by ring
    rw [hre, SubstExpr.eval_cond_add (by omega),
      SubstExpr.eval_cond_of_lt (by omega), SubstExpr.eval_bit,
      eval_comp, eval_digits_add_mul (by omega), eval_digits_add_mul (by omega)]
    simp [eval_affine, Nat.testBit_eq_false_of_lt (hsrcLt j hj)]

private theorem fanout_commandExpr (a w d u : ℕ) (srcE : WireExpr) :
    (DagWires.commandExpr a w d u srcE).fanout ≤ 2 + ((a + (w + 1)) + 1) := by
  simp only [DagWires.commandExpr, SubstExpr.fanout, WireExpr.fanout]
  split_ifs <;> omega

theorem buildAugmentedWriterCheck_extends (s : DagState) {a w : ℕ} (d u n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (srcE : WireExpr) (base : ℕ) :
    s.Extends (s.buildAugmentedWriterCheck d u n advice srcE base).1 := by
  dsimp only [DagState.buildAugmentedWriterCheck]
  exact (DagState.push_extends _ _).trans ((buildAugmentedReadCheck_extends _ _ _ _ _).trans
    (DagState.push_extends _ _))

theorem buildAugmentedWriterCheck_nil_invariants {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget a w d_cmd u n base : ℕ} {srcE : WireExpr}
    {st : DagState}
    (hbg : 3 ≤ budget) (ha : 1 ≤ a) (hdCmd : 2 ≤ d_cmd)
    (hbasePos : 0 < base) (hbaseLt : base + n ≤ 2 ^ a)
    (hsrcLt : ∀ j < d_cmd, srcE.eval j < 2 ^ (a - 1))
    (hRW : 2 + a + ((a + Nat.clog 2 ((d_cmd + u) + n)) + ((a + ((w + 1) + (w + 1))) + 1)) ≤
      5 * ((a + (w + 1)) + 1))
    (hIn : (st.buildAugmentedWriterCheck (a := a) (w := w) d_cmd u n [] srcE base).1.InDag D) :
    let idx := (st.buildAugmentedWriterCheck (a := a) (w := w) d_cmd u n [] srcE base).2
    let d := Nat.clog 2 ((d_cmd + u) + n)
    let raw := (a + (w + 1)) + 1
    let RW := (a + d) + ((a + ((w + 1) + (w + 1))) + 1)
    AllGatesTrue D idx ∧ OutPreBound D K idx 1 ∧
      ArgPrevOk D K budget idx
        ((2 + raw) * ((1 + raw) * (4 * RW * (49 * d + 80) + 2) + 2) + 2) := by
  dsimp only [DagState.buildAugmentedWriterCheck] at hIn ⊢
  set raw := (a + (w + 1)) + 1
  set inp := d_cmd + (u * raw + n)
  set mid := (d_cmd + u) * raw + n
  set mid2 := ((d_cmd + u) + n) * raw
  set d := Nat.clog 2 ((d_cmd + u) + n)
  set RW := (a + d) + ((a + ((w + 1) + (w + 1))) + 1)
  have hd : 1 ≤ d := (Nat.lt_clog_iff_pow_lt (by decide)).2 (by simp; omega)
  rcases hr1 : st.push (.subst inp mid (DagWires.commandExpr a w d_cmd u srcE)) with ⟨s1, subC⟩
  rcases hr2 : s1.buildAugmentedReadCheck (a := a) (w := w) (d_cmd + u) n [] base with ⟨s2, rc⟩
  rcases hr3 : s2.push (.comp inp rc subC) with ⟨s3, idx⟩
  simp only [hr1, hr2, hr3] at hIn ⊢
  obtain ⟨hIn2, h3x⟩ := hIn.of_push hr3
  have hIn1 : s1.InDag D := (buildAugmentedReadCheck_extends ..).inDag (by rw [hr2]; exact hIn2)
  obtain ⟨-, h1x⟩ := hIn1.of_push hr1
  have hRC := buildAugmentedReadCheck_nil_invariants hD hB hK hbg hd hbasePos hbaseLt hRW
    (by rw [hr2]; exact hIn2)
  rw [hr2] at hRC
  have hAGidx : AllGatesTrue D idx := allGates_comp_left hD h3x hRC.1
  have hPreIdx : OutPreBound D K idx 1 := outPreBound_comp_allGates hD h3x hRC.1 hRC.2.1
  -- On the command rows, the read substitution acts as the identity.
  dsimp only [DagState.buildAugmentedReadCheck] at hr2
  rcases hb1 : s1.push (.subst mid mid2 (DagWires.readTraceExpr a w (d_cmd + u) base)) with
    ⟨sb1, subR⟩
  rw [hb1] at hr2; dsimp only at hr2
  rcases hb2 : sb1.buildAdviceTraceCheck (a := a) (w := w + 1) ((d_cmd + u) + n) [] with
    ⟨sb2, atc⟩
  rw [hb2] at hr2; dsimp only at hr2
  obtain ⟨hInsb2, hrcx⟩ := hIn2.of_push hr2
  have hInsb1 : sb1.InDag D := (buildAdviceTraceCheck_extends ..).inDag (by rw [hb2]; exact hInsb2)
  obtain ⟨-, hsubRx⟩ := hInsb1.of_push hb1
  refine ⟨hAGidx, hPreIdx, argPrevOk_subst_bound hD hB hK h3x h1x
    (DagWires.nondeg_commandExpr a w d_cmd u srcE) hRC.2.2
    (fanout_commandExpr a w d_cmd u srcE) (by omega) ?_⟩
  intro fl wire lim hfl hfln hw1 hw2 sup
  refine search_comp_subst hD hK hrcx hsubRx (Nat.mul_pos (by omega) (by omega)) hfl ?_
  intro hne hatc img
  refine search_advice_rows hD hB hK (start := 0) (stop := d_cmd) (sup := img) hb2 hInsb2
    hd hRW hbg hatc (by omega) (by omega) ?_ ?_
  · intro himg
    have heq : sup = (DagWires.commandExpr a w d_cmd u srcE).constSupport mid
        (decide (wire = inp + 1)) := subst_const_support h1x (by omega) hw1 hw2
    have h := commandExpr_constSupport_bounds a w d_cmd u n srcE (decide (wire = inp + 1))
    dsimp only at h
    rw [← heq] at h
    have hhi := h.resolve_left hne.not_ge
    have h' := readTraceExpr_inputImage_prefix (a := a) (w := w) (u := d_cmd + u)
      (base := base) (m := mid2) (lo := sup.1) (hi := sup.2)
      (hhi.trans (Nat.mul_le_mul_right raw (Nat.le_add_right d_cmd u)))
    have heq' : img = (DagWires.readTraceExpr a w (d_cmd + u) base).inputImage
        mid2 sup.1 sup.2 := by simp [img, childSupportImage, hsubRx]
    dsimp only at h'
    rw [← heq'] at h'
    exact ⟨by simp, (h'.resolve_left himg.not_ge).trans hhi⟩
  · intro _ j _ hj
    obtain ⟨col, hcol, hev, hflag⟩ := commandExpr_row_hit (w := w) (u := u) ha hsrcLt
      (decide (wire = inp + 1)) j hj
    have hp : j * raw + col < (d_cmd + u) * raw := by
      have := Nat.mul_le_mul_right raw (show j + 1 ≤ d_cmd + u by omega)
      rw [Nat.succ_mul] at this
      omega
    have hp₁ : j * raw + col < mid := hp.trans_le (Nat.le_add_right _ _)
    have hp₂ : j * raw + col < mid2 :=
      hp.trans_le (Nat.mul_le_mul_right raw (Nat.le_add_right _ _))
    have hevR : (DagWires.readTraceExpr a w (d_cmd + u) base).eval (j * raw + col) =
        .inl (j * raw + col) := by
      unfold DagWires.readTraceExpr
      dsimp only
      rw [SubstExpr.eval_cond_zero_of_lt hp]
      simp [SubstExpr.eval_inp]
    exact ⟨col, hcol, hflag, subst_input_hit hD hK hsubRx hp₂ hevR hp₁ (sup := sup)
      (subst_const_hit hD hB hK h1x fl hw1 hw2 hp₁ hev)⟩

/-! ### Part B: Compositional bounds for all remaining components of `buildAugmentedGraphRaw` -/

private theorem outPreBound_mono {D : AugDag} {K : DagCache} {i B1 B2 : ℕ}
    (h : OutPreBound D K i B1) (hle : B1 ≤ B2) : OutPreBound D K i B2 := by
  intro fuel w hf hfn
  obtain ⟨os, hos, hlen⟩ := h fuel w hf hfn
  exact ⟨os, hos, hlen.trans hle⟩

private theorem outPreBound_comp_mul {D : AugDag} (hD : D.ChildrenEarlier) {K : DagCache}
    {i n d c Bc Bd : ℕ} (hx : D.nodes[i]? = some (.comp n d c))
    (hBc : 1 ≤ Bc) (hc : OutPreBound D K c Bc) (hd : OutPreBound D K d Bd) :
    OutPreBound D K i (Bc * Bd) := by
  refine outPreBound_mono (outPreBound_comp hD hx hc hd) ?_
  have h1 : Bd ≤ Bc * Bd := by simpa using Nat.mul_le_mul_right Bd hBc
  exact max_le h1 le_rfl

private theorem argPrevOk_comp_mul {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget i n d c Bc Cc Cd : ℕ}
    (hx : D.nodes[i]? = some (.comp n d c)) (hBc : 1 ≤ Bc)
    (hPre : OutPreBound D K c Bc) (hc : ArgPrevOk D K budget c Cc)
    (hd : ArgPrevOk D K budget d Cd) :
    ArgPrevOk D K budget i (1 + Bc * Cd + Cc) := by
  refine (argPrevOk_comp_outPre hD hB hK hx hPre hc hd hd.toInput).mono ?_
  have h1 : Cd ≤ Bc * Cd := by simpa using Nat.mul_le_mul_right Cd hBc
  omega

theorem buildShiftRows_extends (s : DagState) (D S t : ℕ) :
    s.Extends (s.buildShiftRows D S t).1 := by
  dsimp only [DagState.buildShiftRows]
  repeat refine DagState.Extends.trans ?_ (DagState.push_extends _ _)
  exact DagState.Extends.refl _

theorem buildShiftRows_invariants {Dg : AugDag} (hD : Dg.ChildrenEarlier) (hB : Dg.WiresBounded)
    {K : DagCache} (hK : K.Valid Dg) {budget D S t : ℕ} {st : DagState}
    (hIn : (st.buildShiftRows D S t).1.InDag Dg) :
    let idx := (st.buildShiftRows D S t).2
    OutPreBound Dg K idx 2 ∧ ArgPrevOk Dg K budget idx 5 := by
  dsimp only [DagState.buildShiftRows] at hIn ⊢
  set front := D + t * D
  set inp := front + t * S
  rcases hr1 : st.push (.wire front (t * D) idE) with ⟨s1, pre⟩
  rcases hr2 : s1.push (.wire inp front idE) with ⟨s2, ca⟩
  rcases hr3 : s2.push (.comp inp pre ca) with ⟨s3, left⟩
  rcases hr4 : s3.push (.wire inp (t * S) (shiftE front)) with ⟨s4, right⟩
  rcases hr5 : s4.push (.append inp left right) with ⟨s5, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hIn [hr1, hr2, hr3, hr4, hr5]
  have hP1 : OutPreBound Dg K pre 1 := outPreBound_wire h1x (by simp [WireExpr.Nondeg])
  have hP2 : OutPreBound Dg K ca 1 := outPreBound_wire h2x (by simp [WireExpr.Nondeg])
  have hP3 : OutPreBound Dg K left 1 := outPreBound_comp_mul hD h3x le_rfl hP2 hP1
  have hP4 : OutPreBound Dg K right 1 := outPreBound_wire h4x (by simp [WireExpr.Nondeg])
  have hA1 : ArgPrevOk Dg K budget pre 1 := argPrevOk_wire h1x
  have hA2 : ArgPrevOk Dg K budget ca 1 := argPrevOk_wire h2x
  have hA3 : ArgPrevOk Dg K budget left 3 := argPrevOk_comp_mul hD hB hK h3x le_rfl hP2 hA2 hA1
  have hA4 : ArgPrevOk Dg K budget right 1 := argPrevOk_wire h4x
  exact ⟨outPreBound_append hD h5x hP3 hP4, argPrevOk_append hD h5x hA3 hA4⟩

theorem buildPrepare_extends (s : DagState) (r w k t : ℕ) :
    s.Extends (s.buildPrepare r w k t).1 := by
  dsimp only [DagState.buildPrepare]
  repeat refine DagState.Extends.trans ?_ (DagState.push_extends _ _)
  exact DagState.Extends.refl _

theorem buildPrepare_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget r w k t : ℕ} {st : DagState}
    (hr : 0 < r) (hw : 0 < w) (hk : 0 < k)
    (hIn : (st.buildPrepare r w k t).1.InDag D) :
    let idx := (st.buildPrepare r w k t).2
    OutPreBound D K idx (1 + (w + 2) * (2 * (r * w + (w + 1)) + 2)) ∧
      ArgPrevOk D K budget idx (w + 14) := by
  dsimp only [DagState.buildPrepare] at hIn ⊢
  set rowW := (r + 2) * k
  set inp := t * rowW + t * (w + 1)
  rcases hr1 : st.push (.wire inp (t * rowW) idE) with ⟨s1, rows⟩
  rcases hr2 : s1.push (.wire inp (t * (w + 1)) (shiftE (t * rowW))) with ⟨s2, slots⟩
  rcases hr3 : s2.push (.wire rowW (2 * k) idE) with ⟨s3, hp⟩
  rcases hr4 : s3.push (.replicate rowW t hp) with ⟨s4, hpRep⟩
  rcases hr5 : s4.push (.comp inp hpRep rows) with ⟨s5, hs⟩
  rcases hr6 : s5.push (.wire rowW (r * w) (DagWires.regPinsExpr w k)) with ⟨s6, rp⟩
  rcases hr7 : s6.push (.replicate rowW t rp) with ⟨s7, rpRep⟩
  rcases hr8 : s7.push (.comp inp rpRep rows) with ⟨s8, rs⟩
  rcases hr9 : s8.push (.append inp rs slots) with ⟨s9, rsSlots⟩
  rcases hr10 : s9.push (.wire (t * (r * w) + t * (w + 1)) (t * (r * w + (w + 1)))
      (DagWires.rowPinsExpr (r * w) (w + 1) t)) with ⟨s10, rpins⟩
  rcases hr11 : s10.push (.comp inp rpins rsSlots) with ⟨s11, right⟩
  rcases hr12 : s11.push (.append inp hs right) with ⟨s12, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x, h9x, h10x, h11x, h12x⟩ :=
    dag_pushes hIn [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12]
  have hP1 : OutPreBound D K rows 1 := outPreBound_wire h1x (by simp [WireExpr.Nondeg])
  have hP2 : OutPreBound D K slots 1 := outPreBound_wire h2x (by simp [WireExpr.Nondeg])
  have hP3 : OutPreBound D K hp 1 := outPreBound_wire h3x (by simp [WireExpr.Nondeg])
  have hP4 : OutPreBound D K hpRep 1 := outPreBound_replicate hD h4x hP3
  have hP5 : OutPreBound D K hs 1 := outPreBound_comp_mul hD h5x le_rfl hP1 hP4
  have hP6 : OutPreBound D K rp (w + 1) :=
    outPreBound_mono
      (outPreBound_wire h6x (DagWires.nondeg_regPinsExpr hk)) (DagWires.fanout_regPinsExpr w k)
  have hP7 : OutPreBound D K rpRep (w + 1) := outPreBound_replicate hD h7x hP6
  have hP8 : OutPreBound D K rs (w + 1) := by
    simpa using outPreBound_comp_mul hD h8x le_rfl hP1 hP7
  have hP9 : OutPreBound D K rsSlots (w + 2) :=
    outPreBound_mono (outPreBound_append hD h9x hP8 hP2) (by omega)
  have hP10 : OutPreBound D K rpins (2 * (r * w + (w + 1)) + 2) :=
    outPreBound_mono
      (outPreBound_wire h10x (DagWires.nondeg_rowPinsExpr t (Nat.mul_pos hr hw) (by omega)))
      (DagWires.fanout_rowPinsExpr (r * w) (w + 1) t)
  have hP11 : OutPreBound D K right ((w + 2) * (2 * (r * w + (w + 1)) + 2)) :=
    outPreBound_comp_mul hD h11x (by omega) hP9 hP10
  have hA1 : ArgPrevOk D K budget rows 1 := argPrevOk_wire h1x
  have hA2 : ArgPrevOk D K budget slots 1 := argPrevOk_wire h2x
  have hA3 : ArgPrevOk D K budget hp 1 := argPrevOk_wire h3x
  have hA4 : ArgPrevOk D K budget hpRep 2 := argPrevOk_replicate hD h4x hA3
  have hA5 : ArgPrevOk D K budget hs 4 := argPrevOk_comp_mul hD hB hK h5x le_rfl hP1 hA1 hA4
  have hA6 : ArgPrevOk D K budget rp 1 := argPrevOk_wire h6x
  have hA7 : ArgPrevOk D K budget rpRep 2 := argPrevOk_replicate hD h7x hA6
  have hA8 : ArgPrevOk D K budget rs 4 := argPrevOk_comp_mul hD hB hK h8x le_rfl hP1 hA1 hA7
  have hA9 : ArgPrevOk D K budget rsSlots 6 := argPrevOk_append hD h9x hA8 hA2
  have hA10 : ArgPrevOk D K budget rpins 1 := argPrevOk_wire h10x
  have hA11 : ArgPrevOk D K budget right (w + 9) :=
    (argPrevOk_comp_mul hD hB hK h11x (by omega) hP9 hA9 hA10).mono (by omega)
  exact ⟨outPreBound_append hD h12x hP5 hP11,
    (argPrevOk_append hD h12x hA5 hA11).mono (by omega)⟩

theorem buildInstructionDecoder_extends (s : DagState) (w : ℕ) :
    s.Extends (s.buildInstructionDecoder w).1 := by
  dsimp only [DagState.buildInstructionDecoder]
  repeat refine DagState.Extends.trans ?_ (DagState.push_extends _ _)
  exact DagState.Extends.refl _

theorem buildInstructionDecoder_invariants {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget w : ℕ} {st : DagState}
    (hIn : (st.buildInstructionDecoder w).1.InDag D) :
    let idx := (st.buildInstructionDecoder w).2
    OutPreBound D K idx 33 ∧ ArgPrevOk D K budget idx 5 := by
  dsimp only [DagState.buildInstructionDecoder] at hIn ⊢
  set argsW := w + (w + w)
  set inp := 5 + argsW
  rcases hr1 : st.push (.leaf 5 (mintermCircuit 5).code) with ⟨s1, mt⟩
  rcases hr2 : s1.push (.wire inp 5 idE) with ⟨s2, ca⟩
  rcases hr3 : s2.push (.comp inp mt ca) with ⟨s3, left⟩
  rcases hr4 : s3.push (.wire inp argsW (shiftE 5)) with ⟨s4, right⟩
  rcases hr5 : s4.push (.append inp left right) with ⟨s5, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hIn [hr1, hr2, hr3, hr4, hr5]
  have hP1 : OutPreBound D K mt 32 := by
    have hlen : (mintermCircuit 5).code.2.length = 32 := by simp [Circuit.code]
    simpa [hlen] using outPreBound_leaf (K := K) h1x
  have hP2 : OutPreBound D K ca 1 := outPreBound_wire h2x (by simp [WireExpr.Nondeg])
  have hP3 : OutPreBound D K left 32 := by
    simpa using outPreBound_comp_mul hD h3x le_rfl hP2 hP1
  have hP4 : OutPreBound D K right 1 := outPreBound_wire h4x (by simp [WireExpr.Nondeg])
  have hA1 : ArgPrevOk D K budget mt 1 := argPrevOk_leaf h1x
  have hA2 : ArgPrevOk D K budget ca 1 := argPrevOk_wire h2x
  have hA3 : ArgPrevOk D K budget left 3 := argPrevOk_comp_mul hD hB hK h3x le_rfl hP2 hA2 hA1
  have hA4 : ArgPrevOk D K budget right 1 := argPrevOk_wire h4x
  exact ⟨outPreBound_append hD h5x hP3 hP4, argPrevOk_append hD h5x hA3 hA4⟩

theorem buildFetchRaw_extends (s : DagState) (w ticks : ℕ) (L : ClockLeaves) :
    s.Extends (s.buildFetchRaw w ticks L).1 := by
  dsimp only [DagState.buildFetchRaw]
  exact (buildCompactLookupRaw_extends _ _ _ _).trans ((buildInstructionDecoder_extends _ _).trans
    ((DagState.push_extends _ _).trans (DagState.push_extends _ _)))

theorem buildFetchRaw_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget w ticks : ℕ} {L : ClockLeaves} {st : DagState}
    (hbg : 1 ≤ budget) (hticks : 1 ≤ ticks)
    (hIn : (st.buildFetchRaw w ticks L).1.InDag D) :
    let idx := (st.buildFetchRaw w ticks L).2
    let k := pcBits L.progLen
    let v := 5 + (w + (w + w))
    let R := k + 1 + v
    let d := batchLookupCircuit.depth ticks k
    OutPreBound D K idx 33 ∧
      ArgPrevOk D K budget idx (R * (10 * d * d + 58 * d + 4 * v + 19) + 12) := by
  dsimp only [DagState.buildFetchRaw] at hIn ⊢
  set k := pcBits L.progLen
  set v := 5 + (w + (w + w))
  set R := k + 1 + v
  set d := batchLookupCircuit.depth ticks k
  rcases hr1 : st.buildCompactLookupRaw w ticks L with ⟨s1, cl⟩
  rcases hr2 : s1.buildInstructionDecoder w with ⟨s2, dec⟩
  rcases hr3 : s2.push (.replicate v ticks dec) with ⟨s3, rep⟩
  rcases hr4 : s3.push (.comp (ticks * k) rep cl) with ⟨s4, idx⟩
  simp only [hr1, hr2, hr3, hr4] at hIn ⊢
  obtain ⟨hIn2, h3x, h4x⟩ := dag_pushes hIn [hr3, hr4]
  have hIn1 : s1.InDag D := (buildInstructionDecoder_extends ..).inDag (by rw [hr2]; exact hIn2)
  have hCL := buildCompactLookupRaw_invariants hD hB hK hbg hticks (by rw [hr1]; exact hIn1)
  rw [hr1] at hCL; dsimp only at hCL
  have hDec := buildInstructionDecoder_invariants hD hB hK (budget := budget)
    (by rw [hr2]; exact hIn2)
  rw [hr2] at hDec; dsimp only at hDec
  have hPrep : OutPreBound D K rep 33 := outPreBound_replicate hD h3x hDec.1
  have hArep : ArgPrevOk D K budget rep 6 := argPrevOk_replicate hD h3x hDec.2
  refine ⟨by simpa using outPreBound_comp_mul hD h4x le_rfl hCL.2.1 hPrep,
    (argPrevOk_comp_mul hD hB hK h4x le_rfl hCL.2.1 hCL.2.2 hArep).mono
      (by change 1 + 1 * 6 + (R * (10 * d * d + 58 * d + 4 * v + 19) + 5) ≤ _; omega)⟩

theorem buildFetchRowsRaw_extends (s : DagState) (w k ticks : ℕ) (L : ClockLeaves) :
    s.Extends (s.buildFetchRowsRaw w k ticks L).1 := by
  dsimp only [DagState.buildFetchRowsRaw]
  exact (DagState.push_extends _ _).trans ((DagState.push_extends _ _).trans
    ((buildFetchRaw_extends _ _ _ _).trans (DagState.push_extends _ _)))

theorem buildFetchRowsRaw_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget w k ticks : ℕ} {L : ClockLeaves} {st : DagState}
    (hbg : 1 ≤ budget) (hticks : 1 ≤ ticks)
    (hIn : (st.buildFetchRowsRaw w k ticks L).1.InDag D) :
    let idx := (st.buildFetchRowsRaw w k ticks L).2
    let Bad := max 1 L.addrCode.2.length
    let kp := pcBits L.progLen
    let v := 5 + (w + (w + w))
    let R := kp + 1 + v
    let d := batchLookupCircuit.depth ticks kp
    let Cft := R * (10 * d * d + 58 * d + 4 * v + 19) + 12
    OutPreBound D K idx (Bad * 33) ∧ ArgPrevOk D K budget idx (Bad * Cft + 3) := by
  dsimp only [DagState.buildFetchRowsRaw] at hIn ⊢
  set Bad := max 1 L.addrCode.2.length
  set kp := pcBits L.progLen
  set v := 5 + (w + (w + w))
  set R := kp + 1 + v
  set d := batchLookupCircuit.depth ticks kp
  set Cft := R * (10 * d * d + 58 * d + 4 * v + 19) + 12
  rcases hr1 : st.push (.leaf (2 * k) L.addrCode) with ⟨s1, ad⟩
  rcases hr2 : s1.push (.replicate (2 * k) ticks ad) with ⟨s2, rep⟩
  rcases hr3 : s2.buildFetchRaw w ticks L with ⟨s3, ft⟩
  rcases hr4 : s3.push (.comp (ticks * (2 * k)) ft rep) with ⟨s4, idx⟩
  simp only [hr1, hr2, hr3, hr4] at hIn ⊢
  obtain ⟨hIn3, h4x⟩ := hIn.of_push hr4
  have hIn2 : s2.InDag D := (buildFetchRaw_extends ..).inDag (by rw [hr3]; exact hIn3)
  obtain ⟨-, h1x, h2x⟩ := dag_pushes hIn2 [hr1, hr2]
  have hPad : OutPreBound D K ad Bad := outPreBound_mono (outPreBound_leaf h1x) (le_max_right _ _)
  have hPrep : OutPreBound D K rep Bad := outPreBound_replicate hD h2x hPad
  have hAad : ArgPrevOk D K budget ad 1 := argPrevOk_leaf h1x
  have hArep : ArgPrevOk D K budget rep 2 := argPrevOk_replicate hD h2x hAad
  have hFt := buildFetchRaw_invariants hD hB hK hbg hticks (by rw [hr3]; exact hIn3)
  rw [hr3] at hFt; dsimp only at hFt
  exact ⟨outPreBound_comp_mul hD h4x (le_max_left _ _) hPrep hFt.1,
    (argPrevOk_comp_mul hD hB hK h4x (le_max_left _ _) hPrep hArep hFt.2).mono
      (by change 1 + Bad * Cft + 2 ≤ Bad * Cft + 3; omega)⟩

theorem buildJointRaw_extends (s : DagState) (r w : ℕ) (L : ClockLeaves) :
    s.Extends (s.buildJointRaw r w L).1 := by
  dsimp only [DagState.buildJointRaw]
  repeat refine DagState.Extends.trans ?_ (DagState.push_extends _ _)
  exact DagState.Extends.refl _

theorem buildJointRaw_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget r w : ℕ} {L : ClockLeaves} {st : DagState}
    (hIn : (st.buildJointRaw r w L).1.InDag D) :
    let idx := (st.buildJointRaw r w L).2
    OutPreBound D K idx (max 1 L.familyCode.2.length + max 1 L.aluCode.2.length) ∧
      ArgPrevOk D K budget idx 5 := by
  dsimp only [DagState.buildJointRaw] at hIn ⊢
  set inp := aluWidth w + (r * w + (w + 1))
  set aluIn := aluWidth w + r * w
  rcases hr1 : st.push (.leaf inp L.familyCode) with ⟨s1, fam⟩
  rcases hr2 : s1.push (.leaf aluIn L.aluCode) with ⟨s2, aluN⟩
  rcases hr3 : s2.push (.wire inp aluIn idE) with ⟨s3, pins⟩
  rcases hr4 : s3.push (.comp inp aluN pins) with ⟨s4, right⟩
  rcases hr5 : s4.push (.append inp fam right) with ⟨s5, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x⟩ := dag_pushes hIn [hr1, hr2, hr3, hr4, hr5]
  have hP1 : OutPreBound D K fam (max 1 L.familyCode.2.length) :=
    outPreBound_mono (outPreBound_leaf h1x) (le_max_right _ _)
  have hP2 : OutPreBound D K aluN (max 1 L.aluCode.2.length) :=
    outPreBound_mono (outPreBound_leaf h2x) (le_max_right _ _)
  have hP3 : OutPreBound D K pins 1 := outPreBound_wire h3x (by simp [WireExpr.Nondeg])
  have hP4 : OutPreBound D K right (max 1 L.aluCode.2.length) := by
    simpa using outPreBound_comp_mul hD h4x le_rfl hP3 hP2
  have hA1 : ArgPrevOk D K budget fam 1 := argPrevOk_leaf h1x
  have hA2 : ArgPrevOk D K budget aluN 1 := argPrevOk_leaf h2x
  have hA3 : ArgPrevOk D K budget pins 1 := argPrevOk_wire h3x
  have hA4 : ArgPrevOk D K budget right 3 := argPrevOk_comp_mul hD hB hK h4x le_rfl hP3 hA3 hA2
  exact ⟨outPreBound_append hD h5x hP1 hP4, argPrevOk_append hD h5x hA1 hA4⟩

theorem buildAfterFetch_extends (s : DagState) (a q n t rom c : ℕ) :
    s.Extends (s.buildAfterFetch a q n t rom c).1 := by
  dsimp only [DagState.buildAfterFetch]
  repeat refine DagState.Extends.trans ?_ (DagState.push_extends _ _)
  exact DagState.Extends.refl _

theorem buildAfterFetch_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget a q n t rom c Brom Crom Bc Cc : ℕ} {st : DagState}
    (hq : 0 < q) (hn : 0 < n) (hBrom : OutPreBound D K rom Brom)
    (hCrom : ArgPrevOk D K budget rom Crom)
    (hBc : OutPreBound D K c Bc) (hCc : ArgPrevOk D K budget c Cc)
    (hIn : (st.buildAfterFetch a q n t rom c).1.InDag D) :
    let idx := (st.buildAfterFetch a q n t rom c).2
    let Bmid := (Brom + 1) * (2 * (q + n) + 2)
    OutPreBound D K idx (Bmid * Bc) ∧
      ArgPrevOk D K budget idx (1 + Bmid * (Cc + 1) + (Brom + Crom + 6)) := by
  dsimp only [DagState.buildAfterFetch] at hIn ⊢
  set inp := t * a + t * n
  set Bmid := (Brom + 1) * (2 * (q + n) + 2)
  rcases hr1 : st.push (.wire inp (t * a) idE) with ⟨s1, ca⟩
  rcases hr2 : s1.push (.comp inp rom ca) with ⟨s2, left⟩
  rcases hr3 : s2.push (.wire inp (t * n) (shiftE (t * a))) with ⟨s3, right⟩
  rcases hr4 : s3.push (.append inp left right) with ⟨s4, app⟩
  rcases hr5 : s4.push (.wire (t * q + t * n) (t * (q + n)) (DagWires.rowPinsExpr q n t)) with
    ⟨s5, rp⟩
  rcases hr6 : s5.push (.comp inp rp app) with ⟨s6, mid⟩
  rcases hr7 : s6.push (.replicate (q + n) t c) with ⟨s7, rep⟩
  rcases hr8 : s7.push (.comp inp rep mid) with ⟨s8, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x⟩ :=
    dag_pushes hIn [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8]
  have hP1 : OutPreBound D K ca 1 := outPreBound_wire h1x (by simp [WireExpr.Nondeg])
  have hP2 : OutPreBound D K left Brom := by
    simpa using outPreBound_comp_mul hD h2x le_rfl hP1 hBrom
  have hP3 : OutPreBound D K right 1 := outPreBound_wire h3x (by simp [WireExpr.Nondeg])
  have hP4 : OutPreBound D K app (Brom + 1) := outPreBound_append hD h4x hP2 hP3
  have hP5 : OutPreBound D K rp (2 * (q + n) + 2) :=
    outPreBound_mono (outPreBound_wire h5x (DagWires.nondeg_rowPinsExpr t hq hn))
      (DagWires.fanout_rowPinsExpr q n t)
  have hP6 : OutPreBound D K mid Bmid := outPreBound_comp_mul hD h6x (by omega) hP4 hP5
  have hP7 : OutPreBound D K rep Bc := outPreBound_replicate hD h7x hBc
  have hA1 : ArgPrevOk D K budget ca 1 := argPrevOk_wire h1x
  have hA2 : ArgPrevOk D K budget left (Crom + 2) :=
    (argPrevOk_comp_mul hD hB hK h2x le_rfl hP1 hA1 hCrom).mono (by omega)
  have hA3 : ArgPrevOk D K budget right 1 := argPrevOk_wire h3x
  have hA4 : ArgPrevOk D K budget app (Crom + 4) :=
    (argPrevOk_append hD h4x hA2 hA3).mono (by omega)
  have hA5 : ArgPrevOk D K budget rp 1 := argPrevOk_wire h5x
  have hA6 : ArgPrevOk D K budget mid (Brom + Crom + 6) :=
    (argPrevOk_comp_mul hD hB hK h6x (by omega) hP4 hA4 hA5).mono (by omega)
  have hA7 : ArgPrevOk D K budget rep (Cc + 1) :=
    (argPrevOk_replicate hD h7x hCc).mono (by omega)
  have hBmidPos : 1 ≤ Bmid := Nat.mul_pos (by omega) (by omega)
  exact ⟨outPreBound_comp_mul hD h8x hBmidPos hP6 hP7,
    argPrevOk_comp_mul hD hB hK h8x hBmidPos hP6 hA6 hA7⟩

theorem buildJoin_extends (s : DagState) (n t a b l r : ℕ) :
    s.Extends (s.buildJoin n t a b l r).1 := by
  dsimp only [DagState.buildJoin]
  repeat refine DagState.Extends.trans ?_ (DagState.push_extends _ _)
  exact DagState.Extends.refl _

theorem buildJoin_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget n t a b l r Bl Cl Br Cr : ℕ} {st : DagState}
    (ha : 0 < a) (hb : 0 < b) (hBlPos : 1 ≤ Bl + Br)
    (hBl : OutPreBound D K l Bl) (hCl : ArgPrevOk D K budget l Cl)
    (hBr : OutPreBound D K r Br) (hCr : ArgPrevOk D K budget r Cr)
    (hIn : (st.buildJoin n t a b l r).1.InDag D) :
    let idx := (st.buildJoin n t a b l r).2
    OutPreBound D K idx ((Bl + Br) * (2 * (a + b) + 2)) ∧
      ArgPrevOk D K budget idx (Bl + Br + Cl + Cr + 2) := by
  dsimp only [DagState.buildJoin] at hIn ⊢
  rcases hr1 : st.push (.append n l r) with ⟨s1, app⟩
  rcases hr2 : s1.push (.wire (t * a + t * b) (t * (a + b)) (DagWires.rowPinsExpr a b t)) with
    ⟨s2, rp⟩
  rcases hr3 : s2.push (.comp n rp app) with ⟨s3, idx⟩
  simp only [hr1, hr2, hr3] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x⟩ := dag_pushes hIn [hr1, hr2, hr3]
  have hP1 : OutPreBound D K app (Bl + Br) := outPreBound_append hD h1x hBl hBr
  have hP2 : OutPreBound D K rp (2 * (a + b) + 2) :=
    outPreBound_mono (outPreBound_wire h2x (DagWires.nondeg_rowPinsExpr t ha hb))
      (DagWires.fanout_rowPinsExpr a b t)
  have hA1 : ArgPrevOk D K budget app (1 + Cl + Cr) := argPrevOk_append hD h1x hCl hCr
  have hA2 : ArgPrevOk D K budget rp 1 := argPrevOk_wire h2x
  exact ⟨outPreBound_comp_mul hD h3x hBlPos hP1 hP2,
    (argPrevOk_comp_mul hD hB hK h3x hBlPos hP1 hA1 hA2).mono (by omega)⟩

theorem buildRowAux_extends (s : DagState) (Dw S t : ℕ) :
    s.Extends (s.buildRowAux Dw S t).1 := by
  dsimp only [DagState.buildRowAux]
  exact (buildShiftRows_extends _ _ _ _).trans ((DagState.push_extends _ _).trans
    ((DagState.push_extends _ _).trans ((DagState.push_extends _ _).trans
      ((DagState.push_extends _ _).trans ((DagState.push_extends _ _).trans
        ((DagState.push_extends _ _).trans ((buildJoin_extends _ _ _ _ _ _ _).trans
          (buildJoin_extends _ _ _ _ _ _ _))))))))

theorem buildRowAux_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget Dw S t : ℕ} {st : DagState}
    (hDw : 0 < Dw) (hS : 0 < S)
    (hIn : (st.buildRowAux Dw S t).1.InDag D) :
    let idx := (st.buildRowAux Dw S t).2
    let Bns := 2 * (2 * (Dw + S) + 2)
    OutPreBound D K idx ((2 + Bns) * (2 * (Dw + (Dw + S)) + 2)) ∧
      ArgPrevOk D K budget idx (2 + Bns + 20) := by
  dsimp only [DagState.buildRowAux] at hIn ⊢
  set inp := PublicClock.clockWidth Dw S t
  set Bns := 2 * (2 * (Dw + S) + 2)
  rcases hr1 : st.buildShiftRows Dw S t with ⟨s1, sh⟩
  rcases hr2 : s1.push (.wire (t * Dw + t * S) (t * Dw) idE) with ⟨s2, ca1⟩
  rcases hr3 : s2.push (.comp inp ca1 sh) with ⟨s3, prior⟩
  rcases hr4 : s3.push (.wire (Dw + t * Dw) (t * Dw) (shiftE Dw)) with ⟨s4, na1⟩
  rcases hr5 : s4.push (.wire inp (Dw + t * Dw) idE) with ⟨s5, ca2⟩
  rcases hr6 : s5.push (.comp inp na1 ca2) with ⟨s6, next⟩
  rcases hr7 : s6.push (.wire inp (t * S) (shiftE (Dw + t * Dw))) with ⟨s7, slots⟩
  rcases hr8 : s7.buildJoin inp t Dw S next slots with ⟨s8, ns⟩
  rcases hr9 : s8.buildJoin inp t Dw (Dw + S) prior ns with ⟨s9, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9] at hIn ⊢
  have hIn8 : s8.InDag D := (buildJoin_extends ..).inDag (by rw [hr9]; exact hIn)
  have hIn7 : s7.InDag D := (buildJoin_extends ..).inDag (by rw [hr8]; exact hIn8)
  obtain ⟨hIn1, h2x, h3x, h4x, h5x, h6x, h7x⟩ := dag_pushes hIn7 [hr2, hr3, hr4, hr5, hr6, hr7]
  have hSh := buildShiftRows_invariants hD hB hK (budget := budget) (by rw [hr1]; exact hIn1)
  rw [hr1] at hSh; dsimp only at hSh
  have hP2 : OutPreBound D K ca1 1 := outPreBound_wire h2x (by simp [WireExpr.Nondeg])
  have hP3 : OutPreBound D K prior 2 := by
    simpa using outPreBound_comp_mul hD h3x (by omega) hSh.1 hP2
  have hP4 : OutPreBound D K na1 1 := outPreBound_wire h4x (by simp [WireExpr.Nondeg])
  have hP5 : OutPreBound D K ca2 1 := outPreBound_wire h5x (by simp [WireExpr.Nondeg])
  have hP6 : OutPreBound D K next 1 := outPreBound_comp_mul hD h6x le_rfl hP5 hP4
  have hP7 : OutPreBound D K slots 1 := outPreBound_wire h7x (by simp [WireExpr.Nondeg])
  have hA2 : ArgPrevOk D K budget ca1 1 := argPrevOk_wire h2x
  have hA3 : ArgPrevOk D K budget prior 8 :=
    (argPrevOk_comp_mul hD hB hK h3x (by omega) hSh.1 hSh.2 hA2).mono (by omega)
  have hA4 : ArgPrevOk D K budget na1 1 := argPrevOk_wire h4x
  have hA5 : ArgPrevOk D K budget ca2 1 := argPrevOk_wire h5x
  have hA6 : ArgPrevOk D K budget next 3 := argPrevOk_comp_mul hD hB hK h6x le_rfl hP5 hA5 hA4
  have hA7 : ArgPrevOk D K budget slots 1 := argPrevOk_wire h7x
  have hNs := buildJoin_invariants hD hB hK hDw hS (by omega) hP6 hA6 hP7 hA7
    (by rw [hr8]; exact hIn8)
  rw [hr8] at hNs; dsimp only at hNs
  have hRes := buildJoin_invariants hD hB hK (a := Dw) (b := Dw + S) hDw (by omega) (by omega)
    hP3 hA3 hNs.1 hNs.2 (by rw [hr9]; exact hIn)
  rw [hr9] at hRes; dsimp only at hRes
  exact ⟨hRes.1, hRes.2.mono (by omega)⟩

theorem buildComparisonBankRaw_extends (s : DagState) (r w k : ℕ) (L : ClockLeaves) :
    s.Extends (s.buildComparisonBankRaw r w k L).1 := by
  dsimp only [DagState.buildComparisonBankRaw]
  repeat refine DagState.Extends.trans ?_ (DagState.push_extends _ _)
  exact DagState.Extends.refl _

theorem buildComparisonBankRaw_invariants {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget r w k : ℕ} {L : ClockLeaves} {st : DagState}
    (hIn : (st.buildComparisonBankRaw r w k L).1.InDag D) :
    let idx := (st.buildComparisonBankRaw r w k L).2
    let Ball := max 1 L.allInputsCode.2.length
    let Bsel := max 1 L.selCode.2.length
    let Bcmp := max 1 L.cmpCode.2.length
    OutPreBound D K idx (Ball * (Bsel * Bcmp)) ∧
      ArgPrevOk D K budget idx (Ball * (Bsel + 3) + 2) := by
  dsimp only [DagState.buildComparisonBankRaw] at hIn ⊢
  set inp := OutputBuses.actionWidth r w +
    (OutputBuses.rowWidth r k + (OutputBuses.rowWidth r k + (w + 1)))
  set Ball := max 1 L.allInputsCode.2.length
  set Bsel := max 1 L.selCode.2.length
  set Bcmp := max 1 L.cmpCode.2.length
  rcases hr1 : st.push (.leaf inp L.allInputsCode) with ⟨s1, allN⟩
  rcases hr2 : s1.push (.leaf (13 * k) L.selCode) with ⟨s2, selN⟩
  rcases hr3 : s2.push (.leaf (10 * k) L.cmpCode) with ⟨s3, cmpN⟩
  rcases hr4 : s3.push (.comp (13 * k) cmpN selN) with ⟨s4, compN⟩
  rcases hr5 : s4.push (.replicate (13 * k) (r + 2) compN) with ⟨s5, repN⟩
  rcases hr6 : s5.push (.comp inp repN allN) with ⟨s6, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x, h6x⟩ := dag_pushes hIn [hr1, hr2, hr3, hr4, hr5, hr6]
  have hP1 : OutPreBound D K allN Ball := outPreBound_mono (outPreBound_leaf h1x) (le_max_right _ _)
  have hP2 : OutPreBound D K selN Bsel := outPreBound_mono (outPreBound_leaf h2x) (le_max_right _ _)
  have hP3 : OutPreBound D K cmpN Bcmp := outPreBound_mono (outPreBound_leaf h3x) (le_max_right _ _)
  have hP4 : OutPreBound D K compN (Bsel * Bcmp) :=
    outPreBound_comp_mul hD h4x (le_max_left _ _) hP2 hP3
  have hP5 : OutPreBound D K repN (Bsel * Bcmp) := outPreBound_replicate hD h5x hP4
  have hA1 : ArgPrevOk D K budget allN 1 := argPrevOk_leaf h1x
  have hA2 : ArgPrevOk D K budget selN 1 := argPrevOk_leaf h2x
  have hA3 : ArgPrevOk D K budget cmpN 1 := argPrevOk_leaf h3x
  have hA4 : ArgPrevOk D K budget compN (Bsel + 2) :=
    (argPrevOk_comp_mul hD hB hK h4x (le_max_left _ _) hP2 hA2 hA3).mono (by omega)
  have hA5 : ArgPrevOk D K budget repN (Bsel + 3) :=
    (argPrevOk_replicate hD h5x hA4).mono (by omega)
  exact ⟨outPreBound_comp_mul hD h6x (le_max_left _ _) hP1 hP5,
    (argPrevOk_comp_mul hD hB hK h6x (le_max_left _ _) hP1 hA1 hA5).mono
      (by change 1 + Ball * (Bsel + 3) + 1 ≤ Ball * (Bsel + 3) + 2; omega)⟩

theorem buildEmitRowRaw_extends (s : DagState) (r w k : ℕ) (L : ClockLeaves) :
    s.Extends (s.buildEmitRowRaw r w k L).1 := by
  dsimp only [DagState.buildEmitRowRaw]
  repeat refine DagState.Extends.trans ?_ (DagState.push_extends _ _)
  exact DagState.Extends.refl _

theorem buildEmitRowRaw_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget r w k : ℕ} {L : ClockLeaves} {st : DagState}
    (hIn : (st.buildEmitRowRaw r w k L).1.InDag D) :
    let idx := (st.buildEmitRowRaw r w k L).2
    OutPreBound D K idx (2 * max 1 L.emitCode.2.length) ∧ ArgPrevOk D K budget idx 4 := by
  dsimp only [DagState.buildEmitRowRaw] at hIn ⊢
  set inp := OutputBuses.actionWidth r w +
    (OutputBuses.rowWidth r k + (OutputBuses.rowWidth r k + (w + 1)))
  rcases hr1 : st.push (.wire inp (k + OutputBuses.packetWidth w) (DagWires.emitterPinsExpr r w k))
    with ⟨s1, pins⟩
  rw [hr1] at hIn; dsimp only at hIn ⊢
  rcases hr2 : s1.push (.leaf (k + OutputBuses.packetWidth w) L.emitCode) with ⟨s2, em⟩
  rcases hr3 : s2.push (.comp inp em pins) with ⟨s3, idx⟩
  simp only [hr2, hr3] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x⟩ := dag_pushes hIn [hr1, hr2, hr3]
  have hP1 : OutPreBound D K pins 2 := by
    simpa [DagWires.fanout_emitterPinsExpr] using
      outPreBound_wire (K := K) h1x (DagWires.nondeg_emitterPinsExpr r w k)
  have hP2 : OutPreBound D K em (max 1 L.emitCode.2.length) :=
    outPreBound_mono (outPreBound_leaf h2x) (le_max_right _ _)
  have hA1 : ArgPrevOk D K budget pins 1 := argPrevOk_wire h1x
  have hA2 : ArgPrevOk D K budget em 1 := argPrevOk_leaf h2x
  exact ⟨outPreBound_comp_mul hD h3x (by omega) hP1 hP2,
    (argPrevOk_comp_mul hD hB hK h3x (by omega) hP1 hA1 hA2).mono (by omega)⟩

/-- Pure-data polynomial `OutPreBound` for `buildActionClockRaw`. -/
def actionClockOutPreBound (L : ClockLeaves) (r w : ℕ) : ℕ :=
  let Bpr := 1 + (w + 2) * (2 * (r * w + (w + 1)) + 2)
  let Bfr := max 1 L.addrCode.2.length * 33
  let Bjt := max 1 L.familyCode.2.length + max 1 L.aluCode.2.length
  let q := aluWidth w
  let n := r * w + (w + 1)
  let Bfa := ((Bfr + 1) * (2 * (q + n) + 2)) * Bjt
  2 * (Bpr * Bfa)

/-- Pure-data polynomial `ArgPrevOk` bound for `buildActionClockRaw`. -/
def actionClockArgPrevBound (L : ClockLeaves) (r w t : ℕ) : ℕ :=
  let Bpr := 1 + (w + 2) * (2 * (r * w + (w + 1)) + 2)
  let Bad := max 1 L.addrCode.2.length
  let Bfr := Bad * 33
  let kp := pcBits L.progLen
  let v := 5 + (w + (w + w))
  let R := kp + 1 + v
  let d := batchLookupCircuit.depth t kp
  let Cfr := Bad * (R * (10 * d * d + 58 * d + 4 * v + 19) + 12) + 3
  let q := aluWidth w
  let n := r * w + (w + 1)
  let Bmid := (Bfr + 1) * (2 * (q + n) + 2)
  let Cfa := 1 + Bmid * 6 + (Bfr + Cfr + 6)
  let CfromR := 1 + Bpr * Cfa + (w + 14)
  1 + 2 * CfromR + 5

theorem actionClockOutPreBound_pos (L : ClockLeaves) (r w : ℕ) :
    1 ≤ actionClockOutPreBound L r w := by
  simp [actionClockOutPreBound, Nat.one_le_iff_ne_zero]

theorem buildActionClockRaw_extends (s : DagState) (r w k t : ℕ) (L : ClockLeaves) :
    s.Extends (s.buildActionClockRaw r w k t L).1 := by
  dsimp only [DagState.buildActionClockRaw]
  exact (buildShiftRows_extends _ _ _ _).trans ((buildPrepare_extends _ _ _ _ _).trans
    ((buildFetchRowsRaw_extends _ _ _ _ _).trans ((buildJointRaw_extends _ _ _ _).trans
      ((buildAfterFetch_extends _ _ _ _ _ _ _).trans ((DagState.push_extends _ _).trans
        (DagState.push_extends _ _))))))

theorem buildActionClockRaw_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget r w k t : ℕ} {L : ClockLeaves} {st : DagState}
    (hbg : 1 ≤ budget) (hr : 0 < r) (hw : 0 < w) (hk : 0 < k) (ht : 1 ≤ t)
    (hIn : (st.buildActionClockRaw r w k t L).1.InDag D) :
    let idx := (st.buildActionClockRaw r w k t L).2
    OutPreBound D K idx (actionClockOutPreBound L r w) ∧
      ArgPrevOk D K budget idx (actionClockArgPrevBound L r w t) := by
  dsimp only [DagState.buildActionClockRaw] at hIn ⊢
  set rowW := (r + 2) * k
  set inp := (rowW + t * rowW) + t * (w + 1)
  set midIn := t * rowW + t * (w + 1)
  rcases hr1 : st.buildShiftRows rowW (w + 1) t with ⟨s1, sh⟩
  rcases hr2 : s1.buildPrepare r w k t with ⟨s2, pr⟩
  rcases hr3 : s2.buildFetchRowsRaw w k t L with ⟨s3, fr⟩
  rcases hr4 : s3.buildJointRaw r w L with ⟨s4, jt⟩
  simp only [hr1, hr2, hr3, hr4] at hIn ⊢
  rcases hr5 : s4.buildAfterFetch (2 * k) (aluWidth w) (r * w + (w + 1)) t fr jt
    with ⟨s5, fa⟩
  rw [hr5] at hIn; dsimp only at hIn ⊢
  rcases hr6 : s5.push (.comp midIn fa pr) with ⟨s6, fromR⟩
  rcases hr7 : s6.push (.comp inp fromR sh) with ⟨s7, idx⟩
  simp only [hr6, hr7] at hIn ⊢
  obtain ⟨hIn5, h6x, h7x⟩ := dag_pushes hIn [hr6, hr7]
  have hIn4 : s4.InDag D := (buildAfterFetch_extends ..).inDag (by rw [hr5]; exact hIn5)
  have hIn3 : s3.InDag D := (buildJointRaw_extends ..).inDag (by rw [hr4]; exact hIn4)
  have hIn2 : s2.InDag D := (buildFetchRowsRaw_extends ..).inDag (by rw [hr3]; exact hIn3)
  have hIn1 : s1.InDag D := (buildPrepare_extends ..).inDag (by rw [hr2]; exact hIn2)
  have hSh := buildShiftRows_invariants hD hB hK (budget := budget) (by rw [hr1]; exact hIn1)
  rw [hr1] at hSh; dsimp only at hSh
  have hPr := buildPrepare_invariants hD hB hK (budget := budget) hr hw hk (by rw [hr2]; exact hIn2)
  rw [hr2] at hPr; dsimp only at hPr
  have hFr := buildFetchRowsRaw_invariants hD hB hK hbg ht (by rw [hr3]; exact hIn3)
  rw [hr3] at hFr; dsimp only at hFr
  have hJt := buildJointRaw_invariants hD hB hK (budget := budget) (by rw [hr4]; exact hIn4)
  rw [hr4] at hJt; dsimp only at hJt
  have hFa := buildAfterFetch_invariants hD hB hK (a := 2 * k) (q := aluWidth w)
    (n := r * w + (w + 1)) (t := t) (by unfold aluWidth; omega) (by omega)
    hFr.1 hFr.2 hJt.1 hJt.2 (by rw [hr5]; exact hIn5)
  rw [hr5] at hFa; dsimp only at hFa
  have hPfromR := outPreBound_comp_mul hD h6x (by omega) hPr.1 hFa.1
  have hAfromR := argPrevOk_comp_mul hD hB hK h6x (by omega) hPr.1 hPr.2 hFa.2
  exact ⟨outPreBound_comp_mul hD h7x (by omega) hSh.1 hPfromR,
    argPrevOk_comp_mul hD hB hK h7x (by omega) hSh.1 hSh.2 hAfromR⟩

/-- Pure-data polynomial `OutPreBound` for `buildEventCircuitryRaw`. -/
def eventCircuitryOutPreBound (L : ClockLeaves) (r w k : ℕ) : ℕ :=
  let Dw := OutputBuses.rowWidth r k
  let S := w + 1
  let auxW := Dw + (Dw + S)
  let Bact := actionClockOutPreBound L r w
  let Bns := 2 * (2 * (Dw + S) + 2)
  let Baux := (2 + Bns) * (2 * (Dw + (Dw + S)) + 2)
  let Bjoin := (Bact + Baux) * (2 * (OutputBuses.actionWidth r w + auxW) + 2)
  let Ball := max 1 L.allInputsCode.2.length
  let Bsel := max 1 L.selCode.2.length
  let Bcmp := max 1 L.cmpCode.2.length
  let Bcb := Ball * (Bsel * Bcmp)
  let Bem := 2 * max 1 L.emitCode.2.length
  Bjoin * (Bcb + Bem)

/-- Pure-data polynomial `ArgPrevOk` bound for `buildEventCircuitryRaw`. -/
def eventCircuitryArgPrevBound (L : ClockLeaves) (r w k t : ℕ) : ℕ :=
  let Dw := OutputBuses.rowWidth r k
  let S := w + 1
  let auxW := Dw + (Dw + S)
  let Bact := actionClockOutPreBound L r w
  let Cact := actionClockArgPrevBound L r w t
  let Bns := 2 * (2 * (Dw + S) + 2)
  let Baux := (2 + Bns) * (2 * (Dw + (Dw + S)) + 2)
  let Caux := 2 + Bns + 20
  let Bjoin := (Bact + Baux) * (2 * (OutputBuses.actionWidth r w + auxW) + 2)
  let Cjoin := Bact + Baux + Cact + Caux + 2
  let Ball := max 1 L.allInputsCode.2.length
  let Bsel := max 1 L.selCode.2.length
  let Ccb := Ball * (Bsel + 3) + 2
  let Cboth := Ccb + 7
  1 + Bjoin * Cboth + Cjoin

theorem eventCircuitryOutPreBound_pos (L : ClockLeaves) (r w k : ℕ) :
    1 ≤ eventCircuitryOutPreBound L r w k := by
  simp [eventCircuitryOutPreBound, Nat.one_le_iff_ne_zero]

theorem buildEventCircuitryRaw_extends (s : DagState) (r w k t : ℕ) (L : ClockLeaves) :
    s.Extends (s.buildEventCircuitryRaw r w k t L).1 := by
  dsimp only [DagState.buildEventCircuitryRaw]
  exact (buildActionClockRaw_extends _ _ _ _ _ _).trans ((buildRowAux_extends _ _ _ _).trans
    ((buildJoin_extends _ _ _ _ _ _ _).trans ((buildComparisonBankRaw_extends _ _ _ _ _).trans
      ((DagState.push_extends _ _).trans ((buildEmitRowRaw_extends _ _ _ _ _).trans
        ((DagState.push_extends _ _).trans ((DagState.push_extends _ _).trans
          (DagState.push_extends _ _))))))))

theorem buildEventCircuitryRaw_invariants {D : AugDag}
    (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget r w k t : ℕ} {L : ClockLeaves} {st : DagState}
    (hbg : 1 ≤ budget) (hr : 0 < r) (hw : 0 < w) (hk : 0 < k) (ht : 1 ≤ t)
    (hIn : (st.buildEventCircuitryRaw r w k t L).1.InDag D) :
    let idx := (st.buildEventCircuitryRaw r w k t L).2
    OutPreBound D K idx (eventCircuitryOutPreBound L r w k) ∧
      ArgPrevOk D K budget idx (eventCircuitryArgPrevBound L r w k t) := by
  dsimp only [DagState.buildEventCircuitryRaw] at hIn ⊢
  set Dw := OutputBuses.rowWidth r k
  set inp := PublicClock.clockWidth Dw (w + 1) t
  set auxW := Dw + (Dw + (w + 1))
  set rowIn := OutputBuses.actionWidth r w + auxW
  rcases hr1 : st.buildActionClockRaw r w k t L with ⟨s1, act⟩
  rcases hr2 : s1.buildRowAux Dw (w + 1) t with ⟨s2, aux⟩
  rcases hr3 : s2.buildJoin inp t (OutputBuses.actionWidth r w) auxW act aux with ⟨s3, joined⟩
  rcases hr4 : s3.buildComparisonBankRaw r w k L with ⟨s4, cbank⟩
  rcases hr5 : s4.push (.replicate rowIn t cbank) with ⟨s5, bankRep⟩
  rcases hr6 : s5.buildEmitRowRaw r w k L with ⟨s6, em⟩
  rcases hr7 : s6.push (.replicate rowIn t em) with ⟨s7, emRep⟩
  rcases hr8 : s7.push (.append (t * rowIn) bankRep emRep) with ⟨s8, both⟩
  rcases hr9 : s8.push (.comp inp both joined) with ⟨s9, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9] at hIn ⊢
  obtain ⟨hIn6, h7x, h8x, h9x⟩ := dag_pushes hIn [hr7, hr8, hr9]
  have hIn5 : s5.InDag D := (buildEmitRowRaw_extends ..).inDag (by rw [hr6]; exact hIn6)
  obtain ⟨hIn4, h5x⟩ := hIn5.of_push hr5
  have hIn3 : s3.InDag D := (buildComparisonBankRaw_extends ..).inDag (by rw [hr4]; exact hIn4)
  have hIn2 : s2.InDag D := (buildJoin_extends ..).inDag (by rw [hr3]; exact hIn3)
  have hIn1 : s1.InDag D := (buildRowAux_extends ..).inDag (by rw [hr2]; exact hIn2)
  have hAct := buildActionClockRaw_invariants hD hB hK hbg hr hw hk ht (by rw [hr1]; exact hIn1)
  rw [hr1] at hAct; dsimp only at hAct
  have hDwPos : 0 < Dw := Nat.mul_pos (by omega) hk
  have hAux := buildRowAux_invariants hD hB hK (budget := budget) (Dw := Dw) (S := w + 1) (t := t)
    hDwPos (by omega) (by rw [hr2]; exact hIn2)
  rw [hr2] at hAux; dsimp only at hAux
  have hActPos : 0 < OutputBuses.actionWidth r w := by simp [OutputBuses.actionWidth]
  have hJoin := buildJoin_invariants hD hB hK (a := OutputBuses.actionWidth r w) (b := auxW)
    hActPos (by omega)
    (le_trans (actionClockOutPreBound_pos L r w) (Nat.le_add_right _ _))
    hAct.1 hAct.2 hAux.1 hAux.2 (by rw [hr3]; exact hIn3)
  rw [hr3] at hJoin; dsimp only at hJoin
  have hCb :=
    buildComparisonBankRaw_invariants hD hB hK (budget := budget) (by rw [hr4]; exact hIn4)
  rw [hr4] at hCb; dsimp only at hCb
  have hEm := buildEmitRowRaw_invariants hD hB hK (budget := budget) (by rw [hr6]; exact hIn6)
  rw [hr6] at hEm; dsimp only at hEm
  have hPbank : OutPreBound D K bankRep _ := outPreBound_replicate hD h5x hCb.1
  have hAbank : ArgPrevOk D K budget bankRep _ := argPrevOk_replicate hD h5x hCb.2
  have hPem : OutPreBound D K emRep _ := outPreBound_replicate hD h7x hEm.1
  have hAem : ArgPrevOk D K budget emRep 5 := (argPrevOk_replicate hD h7x hEm.2).mono (by omega)
  have hPboth := outPreBound_append hD h8x hPbank hPem
  have hAboth : ArgPrevOk D K budget both (max 1 L.allInputsCode.2.length *
      (max 1 L.selCode.2.length + 3) + 2 + 7) :=
    (argPrevOk_append hD h8x hAbank hAem).mono (by omega)
  have hBjoinPos : 1 ≤ (actionClockOutPreBound L r w +
      (2 + 2 * (2 * (Dw + (w + 1)) + 2)) * (2 * (Dw + (Dw + (w + 1))) + 2)) *
      (2 * (OutputBuses.actionWidth r w + auxW) + 2) :=
    Nat.mul_pos
      (lt_of_lt_of_le (actionClockOutPreBound_pos L r w) (Nat.le_add_right _ _)) (by omega)
  exact ⟨outPreBound_comp_mul hD h9x hBjoinPos hJoin.1 hPboth,
    argPrevOk_comp_mul hD hB hK h9x hBjoinPos hJoin.1 hJoin.2 hAboth⟩

theorem buildCheckMemorySlice_extends (s : DagState) (n checks t w adviceLen base : ℕ)
    (addrsSlice valsSlice : List ℕ) (out : ℕ) :
    s.Extends
      (sliceState (s.buildCheckMemorySlice n checks t w adviceLen base
        addrsSlice valsSlice out)) := by
  dsimp only [DagState.buildCheckMemorySlice]
  exact (DagState.push_extends _ _).trans ((DagState.push_extends _ _).trans
    ((buildAdviceTraceCheckSlice_extends _ _ _ _ _ _ _ _).trans
      ((DagState.push_extends _ _).trans ((DagState.push_extends _ _).trans
        (DagState.push_extends _ _)))))

theorem buildCheckMemorySlice_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget n checks t w adviceLen base out Bout Cout : ℕ}
    {addrsSlice valsSlice : List ℕ} {st : DagState}
    (hbg : 1 ≤ budget) (hd : 1 ≤ Nat.clog 2 (adviceLen + t)) (hBoutPos : 1 ≤ Bout)
    (hBout : OutPreBound D K out Bout) (hCout : ArgPrevOk D K budget out Cout)
    (hIn : (sliceState (st.buildCheckMemorySlice n checks t w adviceLen base
      addrsSlice valsSlice out)).InDag D) :
    let idx := sliceRoot (st.buildCheckMemorySlice n checks t w adviceLen base
      addrsSlice valsSlice out)
    let d := Nat.clog 2 (adviceLen + t)
    let RW := ((w + 1) + d) + (((w + 1) + (w + w)) + 1)
    let Catc := 4 * RW * (49 * d + 80) + 2
    let Capp := EventOutput.probeWidth w * Catc + 4
    OutPreBound D K idx (Bout * 2) ∧ ArgPrevOk D K budget idx (1 + Bout * Capp + Cout) := by
  dsimp only [DagState.buildCheckMemorySlice] at hIn ⊢
  set outW := checks + t * EventOutput.outputWidth w
  set d := Nat.clog 2 (adviceLen + t)
  set RW := ((w + 1) + d) + (((w + 1) + (w + w)) + 1)
  set Catc := 4 * RW * (49 * d + 80) + 2
  set Capp := EventOutput.probeWidth w * Catc + 4
  rcases hr1 : st.push (.wire outW outW idE) with ⟨s1, idOut⟩
  rw [hr1] at hIn; dsimp only at hIn ⊢
  rcases hr2 : s1.push (.wire outW (t * EventOutput.probeWidth w) (DagWires.probePinsExpr checks w))
    with ⟨s2, pins⟩
  rw [hr2] at hIn; dsimp only at hIn ⊢
  rcases hr3 : s2.buildAdviceTraceCheckSlice (w + 1) w t adviceLen base addrsSlice valsSlice
    with ⟨⟨s3, atc⟩, subIdx⟩
  rw [hr3] at hIn; dsimp only at hIn ⊢
  rcases hr4 : s3.push (.comp outW atc pins) with ⟨s4, chk⟩
  rcases hr5 : s4.push (.append outW idOut chk) with ⟨s5, app⟩
  rcases hr6 : s5.push (.comp n app out) with ⟨s6, idx⟩
  simp only [hr4, hr5, hr6] at hIn ⊢
  obtain ⟨hIn3, h4x, h5x, h6x⟩ := dag_pushes hIn [hr4, hr5, hr6]
  have hIn2 : s2.InDag D := (buildAdviceTraceCheckSlice_extends ..).inDag (by rw [hr3]; exact hIn3)
  obtain ⟨-, h1x, h2x⟩ := dag_pushes hIn2 [hr1, hr2]
  have hATC := buildAdviceTraceCheckSlice_invariants hD hB hK hbg hd (by rw [hr3]; exact hIn3)
  rw [hr3] at hATC; dsimp only at hATC
  have hP1 : OutPreBound D K idOut 1 := outPreBound_wire h1x (by simp [WireExpr.Nondeg])
  have hP2 : OutPreBound D K pins (EventOutput.probeWidth w) := by
    simpa [DagWires.fanout_probePinsExpr] using
      outPreBound_wire (K := K) h2x (DagWires.nondeg_probePinsExpr checks w)
  have hP4 : OutPreBound D K chk 1 := outPreBound_comp_allGates hD h4x hATC.1 hATC.2.1
  have hP5 : OutPreBound D K app 2 := outPreBound_append hD h5x hP1 hP4
  have hA1 : ArgPrevOk D K budget idOut 1 := argPrevOk_wire h1x
  have hA2 : ArgPrevOk D K budget pins 1 := argPrevOk_wire h2x
  have hA4 : ArgPrevOk D K budget chk (EventOutput.probeWidth w * Catc + 2) :=
    (argPrevOk_comp_mul hD hB hK h4x (by simp [EventOutput.probeWidth]) hP2 hA2 hATC.2.2).mono
      (by change 1 + EventOutput.probeWidth w * Catc + 1 ≤ EventOutput.probeWidth w * Catc + 2
          omega)
  have hA5 : ArgPrevOk D K budget app Capp :=
    (argPrevOk_append hD h5x hA1 hA4).mono (by omega)
  exact ⟨outPreBound_comp_mul hD h6x hBoutPos hBout hP5,
    argPrevOk_comp_mul hD hB hK h6x hBoutPos hBout hCout hA5⟩

theorem buildClockOutputs_extends (s : DagState) (x y n orig writ : ℕ) :
    s.Extends (s.buildClockOutputs x y n orig writ).1 := by
  dsimp only [DagState.buildClockOutputs]
  repeat refine DagState.Extends.trans ?_ (DagState.push_extends _ _)
  exact DagState.Extends.refl _

theorem buildClockOutputs_invariants {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    {K : DagCache} (hK : K.Valid D) {budget x y n orig writ Bo Co Bw Cw : ℕ} {st : DagState}
    (hBo : OutPreBound D K orig Bo) (hCo : ArgPrevOk D K budget orig Co)
    (hBw : OutPreBound D K writ Bw) (hCw : ArgPrevOk D K budget writ Cw)
    (hIn : (st.buildClockOutputs x y n orig writ).1.InDag D) :
    let idx := (st.buildClockOutputs x y n orig writ).2
    OutPreBound D K idx (Bo + Bw + 1) ∧ ArgPrevOk D K budget idx (Co + Cw + 9) := by
  dsimp only [DagState.buildClockOutputs] at hIn ⊢
  rcases hr1 : st.push (.wire (x + y) x idE) with ⟨s1, ca1⟩
  rcases hr2 : s1.push (.comp (x + y) orig ca1) with ⟨s2, left⟩
  rcases hr3 : s2.push (.wire (x + y) y (shiftE x)) with ⟨s3, na1⟩
  rcases hr4 : s3.push (.comp (x + y) writ na1) with ⟨s4, right⟩
  rcases hr5 : s4.push (.append (x + y) left right) with ⟨s5, app1⟩
  rcases hr6 : s5.push (.wire ((x + y) + n) (x + y) idE) with ⟨s6, ca2⟩
  rcases hr7 : s6.push (.comp ((x + y) + n) app1 ca2) with ⟨s7, mid⟩
  rcases hr8 : s7.push (.wire ((x + y) + n) n (shiftE (x + y))) with ⟨s8, na2⟩
  rcases hr9 : s8.push (.append ((x + y) + n) mid na2) with ⟨s9, idx⟩
  simp only [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9] at hIn ⊢
  obtain ⟨-, h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x, h9x⟩ :=
    dag_pushes hIn [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9]
  have hP1 : OutPreBound D K ca1 1 := outPreBound_wire h1x (by simp [WireExpr.Nondeg])
  have hP2 : OutPreBound D K left Bo := by simpa using outPreBound_comp_mul hD h2x le_rfl hP1 hBo
  have hP3 : OutPreBound D K na1 1 := outPreBound_wire h3x (by simp [WireExpr.Nondeg])
  have hP4 : OutPreBound D K right Bw := by simpa using outPreBound_comp_mul hD h4x le_rfl hP3 hBw
  have hP5 : OutPreBound D K app1 (Bo + Bw) := outPreBound_append hD h5x hP2 hP4
  have hP6 : OutPreBound D K ca2 1 := outPreBound_wire h6x (by simp [WireExpr.Nondeg])
  have hP7 : OutPreBound D K mid (Bo + Bw) := by
    simpa using outPreBound_comp_mul hD h7x le_rfl hP6 hP5
  have hP8 : OutPreBound D K na2 1 := outPreBound_wire h8x (by simp [WireExpr.Nondeg])
  have hA1 : ArgPrevOk D K budget ca1 1 := argPrevOk_wire h1x
  have hA2 : ArgPrevOk D K budget left (Co + 2) :=
    (argPrevOk_comp_mul hD hB hK h2x le_rfl hP1 hA1 hCo).mono (by omega)
  have hA3 : ArgPrevOk D K budget na1 1 := argPrevOk_wire h3x
  have hA4 : ArgPrevOk D K budget right (Cw + 2) :=
    (argPrevOk_comp_mul hD hB hK h4x le_rfl hP3 hA3 hCw).mono (by omega)
  have hA5 : ArgPrevOk D K budget app1 (Co + Cw + 5) :=
    (argPrevOk_append hD h5x hA2 hA4).mono (by omega)
  have hA6 : ArgPrevOk D K budget ca2 1 := argPrevOk_wire h6x
  have hA7 : ArgPrevOk D K budget mid (Co + Cw + 7) :=
    (argPrevOk_comp_mul hD hB hK h7x le_rfl hP6 hA6 hA5).mono (by omega)
  have hA8 : ArgPrevOk D K budget na2 1 := argPrevOk_wire h8x
  exact ⟨outPreBound_append hD h9x hP7 hP8, (argPrevOk_append hD h9x hA7 hA8).mono (by omega)⟩

/-! ### Part C: Top-level polynomial step bound and completeness for `augmentedDagSlice` -/

/-- `WriterFits r W n t` forces the writer memory-check depth to satisfy `d_wchk ≤ W + 4`. -/
theorem writerFits_d_wchk_le {r W n t : ℕ} (hW : 1 ≤ W) (h : WriterFits r W n t) :
    Nat.clog 2 ((t * 3 + writerTicks W n t) + Jobs.Writer.StreamPipeline.bitCount W n t) ≤
      W + 4 := by
  have hfit1 : writerBase r W t + ((t + 2) * (n / 8) + 1) < 2 ^ W :=
    h.of_le (Nat.add_le_add_left (le_max_left _ _) _)
  have hfit2 : writerBase r W t + Jobs.Writer.StreamPipeline.bitCount W n t < 2 ^ W :=
    h.of_le (Nat.add_le_add_left (le_max_right _ _) _)
  have hbase_ge : t * (2 * W + 9) + (2 * W + 2) ≤ writerBase r W t := by
    simp only [writerBase, writerInput, commandSource, EventOutput.outputWidth,
      EventOutput.probeWidth, Nat.zero_add, Nat.mul_one]
    have hmul : t * (2 * W + 9) ≤ t * (r + 2) + t * (W + 1 + W + 1 + 3) + 2 * t := by
      have : t * (2 * W + 9) = t * 2 + t * (W + 1 + W + 1 + 3) + 2 * t := by ring
      have hr : t * 2 ≤ t * (r + 2) := Nat.mul_le_mul_left t (by omega)
      omega
    omega
  have h8base : (16 * W + 57) * t + 11 ≤ 8 * writerBase r W t := by
    have h1 : 8 * (t * (2 * W + 9) + (2 * W + 2)) ≤ 8 * writerBase r W t :=
      Nat.mul_le_mul_left 8 hbase_ge
    have h2 : (16 * W + 57) * t + 11 ≤ 8 * (t * (2 * W + 9) + (2 * W + 2)) := by
      have : 8 * (t * (2 * W + 9) + (2 * W + 2)) = (16 * W + 72) * t + (16 * W + 16) := by ring
      have : (16 * W + 57) * t ≤ (16 * W + 72) * t := Nat.mul_le_mul_right t (by omega)
      omega
    exact h2.trans h1
  have hn8 : 5 * (n / 8) ≤ 5 * 2 ^ W := by
    have h1 : n / 8 ≤ (t + 2) * (n / 8) := by
      simpa using Nat.mul_le_mul_right (n / 8) (show 1 ≤ t + 2 by omega)
    omega
  have hsum : (t * 3 + writerTicks W n t) + Jobs.Writer.StreamPipeline.bitCount W n t ≤
      2 ^ (W + 4) := by
    have hpow : 2 ^ (W + 4) = 16 * 2 ^ W := by rw [pow_add]; ring
    have hwt : t * 3 + writerTicks W n t = (16 * W + 57) * t + 5 * (n / 8) + 11 := by
      unfold writerTicks; ring
    omega
  exact (Nat.clog_le_iff_le_pow (by decide)).2 hsum

/-- Pure-data polynomial `OutPreBound` for `buildAugmentedGraphRaw`. -/
def augOutPreBound (origL writL : ClockLeaves) (r w n t pc : ℕ) : ℕ :=
  let W := w + 1
  let kOrig := RowAdjacency.busWidth r W pc t
  let u := writerTicks W n t
  let kWriter := RowAdjacency.busWidth 40 W 0 u
  let Bo := eventCircuitryOutPreBound origL r W kOrig * 2
  let Bw := eventCircuitryOutPreBound writL 40 W kWriter
  (Bo + Bw + 1) * 2

/-- Pure-data polynomial `ArgPrevOk` step bound `rem` for `buildAugmentedGraphRaw`. -/
def augRemBound (origL writL : ClockLeaves) (r w n t pc adviceLen : ℕ) : ℕ :=
  let W := w + 1
  let kOrig := RowAdjacency.busWidth r W pc t
  let u := writerTicks W n t
  let kWriter := RowAdjacency.busWidth 40 W 0 u
  let nReads := Jobs.Writer.StreamPipeline.bitCount W n t
  let BorigClk := eventCircuitryOutPreBound origL r W kOrig
  let CorigClk := eventCircuitryArgPrevBound origL r W kOrig t
  let dAdv := Nat.clog 2 (adviceLen + t)
  let RWadv := ((W + 1) + dAdv) + (((W + 1) + (W + W)) + 1)
  let Catc := 4 * RWadv * (49 * dAdv + 80) + 2
  let CappAdv := EventOutput.probeWidth W * Catc + 4
  let Bo := BorigClk * 2
  let Co := 1 + BorigClk * CappAdv + CorigClk
  let Bw := eventCircuitryOutPreBound writL 40 W kWriter
  let Cw := eventCircuitryArgPrevBound writL 40 W kWriter u
  let Bclk := Bo + Bw + 1
  let Cclk := Co + Cw + 9
  let rawW := (W + 1) + W + 1
  let dW := Nat.clog 2 ((t * 3 + u) + nReads)
  let RWw := ((W + 1) + dW) + (((W + 1) + (W + W)) + 1)
  let CwChk := (2 + rawW) * ((1 + rawW) * (4 * RWw * (49 * dW + 80) + 2) + 2) + 2
  let CappW := (4 + EventOutput.probeWidth W) * CwChk + 4
  1 + Bclk * CappW + Cclk

/-- Every `augmentedDagSlice` (for any advice slice!) satisfies `OutPreBound` and `ArgPrevOk` at
constant `budget = 4` with polynomial step bound `augRemBound`. -/
theorem buildAugmentedGraphRaw_invariants {origL writL : ClockLeaves}
    {r w n t pc adviceLen base : ℕ} {addrsSlice valsSlice : List ℕ}
    (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    {D : AugDag} (hD : D.ChildrenEarlier) (hB : D.WiresBounded) {K : DagCache} (hK : K.Valid D)
    (hEq : D = (DagState.buildAugmentedGraphRaw origL writL r w n t pc adviceLen base
      addrsSlice valsSlice).1) :
    OutPreBound D K D.root (augOutPreBound origL writL r w n t pc) ∧
      ArgPrevOk D K 4 D.root (augRemBound origL writL r w n t pc adviceLen) := by
  subst hEq
  dsimp only [DagState.buildAugmentedGraphRaw, augOutPreBound, augRemBound] at hD hB hK ⊢
  set W := w + 1
  set kOrig := RowAdjacency.busWidth r W pc t
  set u := writerTicks W n t
  set kWriter := RowAdjacency.busWidth 40 W 0 u
  set x := PublicClock.clockWidth (OutputBuses.rowWidth r kOrig) (W + 1) t
  set y := PublicClock.clockWidth (OutputBuses.rowWidth 40 kWriter) (W + 1) u
  set o := t * ((r + 2) * 1) + t * EventOutput.outputWidth W + 1
  set c := u * ((40 + 2) * 1)
  set v := c + u * EventOutput.outputWidth W
  set nReads := Jobs.Writer.StreamPipeline.bitCount W n t
  set outW := (o + v) + nReads
  rcases hr1 : DagState.empty.buildEventCircuitryRaw r W kOrig t origL with ⟨s1, origClock⟩
  rcases hr2 : s1.buildCheckMemorySlice x (t * ((r + 2) * 1)) t W adviceLen base addrsSlice
      valsSlice origClock with ⟨⟨s2, orig⟩, subIdx⟩
  rcases hr3 : s2.buildEventCircuitryRaw 40 W kWriter u writL with ⟨s3, writ⟩
  rcases hr4 : s3.buildClockOutputs x y nReads orig writ with ⟨s4, clkOut⟩
  rcases hr5 : s4.push (.wire outW outW idE) with ⟨s5, idOut⟩
  rcases hr6 : s5.push (.wire outW (t * 3 + (u * EventOutput.probeWidth W + nReads))
      (DagWires.writerInputsExpr (t * 3) o c u w (DagWires.writerSourceExpr r W t))) with ⟨s6, wIn⟩
  rcases hr7 : s6.buildAugmentedWriterCheck (a := W + 1) (w := w) (t * 3) u nReads []
      (DagWires.writerSourceExpr r W t) (writerBase r W t) with ⟨s7, wChk⟩
  rcases hr8 : s7.push (.comp outW wChk wIn) with ⟨s8, chk⟩
  rcases hr9 : s8.push (.append outW idOut chk) with ⟨s9, app⟩
  rcases hr10 : s9.push (.comp ((x + y) + nReads) app clkOut) with ⟨s10, root⟩
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10] at hD hB hK
  dsimp only at hD hB hK ⊢
  set D := s10.toDag root
  have hIn10 : s10.InDag D := ⟨le_rfl, fun _ _ => rfl⟩
  obtain ⟨hIn7, h8x, h9x, h10x⟩ := dag_pushes hIn10 [hr8, hr9, hr10]
  have hIn6 : s6.InDag D := (buildAugmentedWriterCheck_extends ..).inDag (by rw [hr7]; exact hIn7)
  obtain ⟨hIn4, h5x, h6x⟩ := dag_pushes hIn6 [hr5, hr6]
  have hIn3 : s3.InDag D := (buildClockOutputs_extends ..).inDag (by rw [hr4]; exact hIn4)
  have hIn2 : s2.InDag D := (buildEventCircuitryRaw_extends ..).inDag (by rw [hr3]; exact hIn3)
  have hIn1 : s1.InDag D := (buildCheckMemorySlice_extends ..).inDag (by rw [hr2]; exact hIn2)
  have hkOrig : 0 < kOrig := by simp [kOrig, RowAdjacency.busWidth]
  have hkWriter : 0 < kWriter := by simp [kWriter, RowAdjacency.busWidth]
  have huPos : 1 ≤ u := by simp [u, writerTicks]
  have hOrigClk := buildEventCircuitryRaw_invariants hD hB hK (budget := 4)
    (r := r) (w := W) (k := kOrig) (t := t) (L := origL)
    (by omega) (by omega) (by omega) hkOrig (by omega) (by rw [hr1]; exact hIn1)
  rw [hr1] at hOrigClk; dsimp only at hOrigClk
  have hdAdv : 1 ≤ Nat.clog 2 (adviceLen + t) :=
    le_trans (by decide : 1 ≤ Nat.clog 2 2) (Nat.clog_mono_right 2 (by omega))
  have hOrig := buildCheckMemorySlice_invariants hD hB hK (by omega) hdAdv
    (eventCircuitryOutPreBound_pos origL r W kOrig) hOrigClk.1 hOrigClk.2 (by rw [hr2]; exact hIn2)
  rw [hr2] at hOrig; dsimp only at hOrig
  have hWrit := buildEventCircuitryRaw_invariants hD hB hK (budget := 4)
    (r := 40) (w := W) (k := kWriter) (t := u) (L := writL)
    (by omega) (by omega) (by omega) hkWriter huPos (by rw [hr3]; exact hIn3)
  rw [hr3] at hWrit; dsimp only at hWrit
  have hClk := buildClockOutputs_invariants hD hB hK hOrig.1 hOrig.2 hWrit.1 hWrit.2
    (by rw [hr4]; exact hIn4)
  rw [hr4] at hClk; dsimp only at hClk
  have hbasePos : 0 < writerBase r W t := by
    simp only [writerBase, writerInput, commandSource, EventOutput.probeWidth]
    omega
  have hbaseLt : writerBase r W t + nReads ≤ 2 ^ (W + 1) := by
    have h1 : writerBase r W t + nReads < 2 ^ W :=
      hfit.of_le (Nat.add_le_add_left (le_max_right _ _) _)
    have h2 : 2 ^ W ≤ 2 ^ (W + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ W)
    omega
  have hsrcLt : ∀ j < t * 3, (DagWires.writerSourceExpr r W t).eval j < 2 ^ ((W + 1) - 1) := by
    intro j hj
    have hev := DagWires.eval_writerSourceExpr r W t ⟨j, hj⟩
    have hbase : Fits W (writerBase r W t) := hfit.of_le (Nat.le_add_right _ _)
    have hlt := (writerSource r W t hbase ⟨j, hj⟩).isLt
    have hlt2 : (writerSourceIndex r W t ⟨j, hj⟩).val < writerBase r W t := by
      have hi := (writerSource r W t hbase ⟨j, hj⟩)
      have h1 : (writerSourceIndex r W t ⟨j, hj⟩).val < writerInput r W t := by
        let p := finProdFinEquiv.symm (⟨j, hj⟩ : Fin (t * 3))
        have hp : p.1.val * EventOutput.outputWidth W + p.2.val <
            t * EventOutput.outputWidth W := by
          have hm := Nat.mul_le_mul_right (EventOutput.outputWidth W)
            (show p.1.val + 1 ≤ t from p.1.isLt)
          rw [Nat.add_mul] at hm
          have hs : 3 ≤ EventOutput.outputWidth W := by simp [EventOutput.outputWidth]
          have := p.2.isLt
          omega
        simpa only [writerSourceIndex, p, physicalCommandIndex_val, writerInput, commandSource,
          Nat.zero_add, Nat.add_assoc] using
            Nat.add_lt_add_left hp (t * ((r + 2) * 1) + EventOutput.probeWidth W)
      simp only [writerBase]
      omega
    have hfitB : writerBase r W t < 2 ^ W := hbase
    simpa [hev] using hlt2.trans hfitB
  have hdW : Nat.clog 2 ((t * 3 + u) + nReads) ≤ W + 4 := writerFits_d_wchk_le (by omega) hfit
  have hRW : 2 + (W + 1) + (((W + 1) + Nat.clog 2 ((t * 3 + u) + nReads)) +
      (((W + 1) + ((w + 1) + (w + 1))) + 1)) ≤ 5 * (((W + 1) + (w + 1)) + 1) := by
    omega
  have hWChk := buildAugmentedWriterCheck_nil_invariants hD hB hK (budget := 4)
    (by omega) (by omega) (by omega) hbasePos hbaseLt hsrcLt hRW (by rw [hr7]; exact hIn7)
  rw [hr7] at hWChk; dsimp only at hWChk
  have hP5 : OutPreBound D K idOut 1 := outPreBound_wire h5x (by simp [WireExpr.Nondeg])
  have hP6 : OutPreBound D K wIn (4 + EventOutput.probeWidth W) := by
    simpa [W, DagWires.fanout_writerInputsExpr] using outPreBound_wire (K := K) h6x
      (DagWires.nondeg_writerInputsExpr _ _ _ _ _ (DagWires.nondeg_writerSourceExpr _ _ _))
  have hP8 : OutPreBound D K chk 1 := outPreBound_comp_allGates hD h8x hWChk.1 hWChk.2.1
  have hP9 : OutPreBound D K app 2 := outPreBound_append hD h9x hP5 hP8
  have hA5 : ArgPrevOk D K 4 idOut 1 := argPrevOk_wire h5x
  have hA6 : ArgPrevOk D K 4 wIn 1 := argPrevOk_wire h6x
  have hA8 := argPrevOk_comp_mul hD hB hK h8x (by omega) hP6 hA6 hWChk.2.2
  have hA9 : ArgPrevOk D K 4 app ((4 + EventOutput.probeWidth W) *
      ((2 + ((W + 1) + W + 1)) * ((1 + ((W + 1) + W + 1)) *
        (4 * ((W + 1) + Nat.clog 2 ((t * 3 + u) + nReads) + ((W + 1) + (W + W) + 1)) *
          (49 * Nat.clog 2 ((t * 3 + u) + nReads) + 80) + 2) + 2) + 2) + 4) := by
    refine (argPrevOk_append hD h9x hA5 hA8).mono ?_
    change 1 + 1 + (1 + (4 + EventOutput.probeWidth W) *
      ((2 + ((W + 1) + W + 1)) * ((1 + ((W + 1) + W + 1)) *
        (4 * ((W + 1) + Nat.clog 2 ((t * 3 + u) + nReads) + ((W + 1) + (W + W) + 1)) *
          (49 * Nat.clog 2 ((t * 3 + u) + nReads) + 80) + 2) + 2) + 2) + 1) ≤ _
    omega
  exact ⟨outPreBound_comp_mul hD h10x (by omega) hClk.1 hP9,
    argPrevOk_comp_mul hD hB hK h10x (by omega) hClk.1 hClk.2 hA9⟩

/-- Combining `OutPreBound` and `ArgPrevOk` proves `prevConsumerWith` never returns `.unknown`. -/
theorem prevConsumerWith_ne_unknown {D : AugDag} {K : DagCache} {budget i B C rem w k : ℕ}
    (hi : i < D.nodes.length) (hPre : OutPreBound D K i B) (hArg : ArgPrevOk D K budget i C)
    (hrem : C ≤ rem) :
    (D.prevConsumerWith K D.allGates budget rem i w k).1 ≠ .unknown := by
  unfold prevConsumerWith
  dsimp only
  split_ifs with h1 h2
  · exact (hArg D.nodes.length rem w k hi le_rfl hrem).1
  · exact (hArg D.nodes.length rem w (K.arity i) hi le_rfl hrem).1
  · obtain ⟨os, hos, _⟩ := hPre D.nodes.length w hi le_rfl
    rw [hos]
    dsimp only
    cases hmax : maxOptList ((os.filter fun o => decide (o < min (k - K.arity i)
        (K.outputCount i))).map some) with
    | some o => simp
    | none => exact (hArg D.nodes.length rem w (K.arity i) hi le_rfl hrem).1

theorem upstreamWith_isSome {D : AugDag} {K : DagCache} {budget i B C rem wireCount w k : ℕ}
    (hi : i < D.nodes.length) (hPre : OutPreBound D K i B) (hArg : ArgPrevOk D K budget i C)
    (hrem : C ≤ rem) :
    (D.upstreamWith K D.allGates budget rem i wireCount w k).1.isSome := by
  have hne := prevConsumerWith_ne_unknown hi hPre hArg hrem (w := w) (k := k)
  unfold upstreamWith
  dsimp only
  cases h : (D.prevConsumerWith K D.allGates budget rem i w k).1 with
  | unknown => exact absurd h hne
  | hit _ => rfl
  | miss => rfl

theorem terminalPortWith_isSome {D : AugDag} {K : DagCache} {budget i B C rem wireCount w : ℕ}
    (hi : i < D.nodes.length) (hPre : OutPreBound D K i B) (hArg : ArgPrevOk D K budget i C)
    (hrem : C ≤ rem) :
    (D.terminalPortWith K D.allGates budget rem i wireCount w).1.isSome :=
  upstreamWith_isSome hi hPre hArg hrem

theorem pairWordsWith_isSome {D : AugDag} (hD : D.ChildrenEarlier) {K : DagCache} (hK : K.Valid D)
    {budget i n m B C rem wireCount k : ℕ} {Ct : Circuit signature n m}
    (hC : D.Realizes i Ct) (hi : i < D.nodes.length)
    (hPre : OutPreBound D K i B) (hArg : ArgPrevOk D K budget i C) (hrem : C ≤ rem)
    (hk : k < K.arity i + K.outputCount i) :
    (D.pairWordsWith K D.allGates budget rem n i wireCount k).1.isSome := by
  have hlen : K.arity i + K.outputCount i = (PairSweep.orderedConsumers Ct).length := by
    rw [← consumerCount_eq_length hC, consumerCount_eq D, cacheArity hK i, (hK i).2.1]
  have hk' : k < (PairSweep.orderedConsumers Ct).length := hlen ▸ hk
  rw [pairWordsWith_fst hD hK hi, consumerAt_eq hD hC ⟨k, hk'⟩,
    consumerWire_eq hD hC ⟨k, hk'⟩]
  obtain ⟨_, hu⟩ := Option.isSome_iff_exists.mp (upstreamWith_isSome hi hPre hArg hrem
    (wireCount := wireCount) (w := PairSweep.circuitWire Ct (PairSweep.consumerOrder Ct ⟨k, hk'⟩))
    (k := k))
  simp [hu]

/-- Exact agreement of `upstreamWith` on `augmentedDag` with `PairSweep.upstream` at `budget = 4`
and polynomial `rem = augRemBound`. -/
theorem augmentedDag_upstream_eq (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    {L : PairSweep.Layout}
    (hcount : L.count = (PairSweep.orderedConsumers
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit)).length)
    (rest : ℕ → ℕ) {rem wire k : ℕ} (hk : k ≤ L.count)
    (hrem : augRemBound
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth r (w + 1) s.pc t) p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)) (writerInstructions dst))
      r w n t s.pc advice.length ≤ rem) :
    let D := augmentedDag emit addr sel cmp family alu w n t p s advice dst
    (D.upstreamWith D.cache D.allGates 4 rem D.root L.wireCount wire k).1 =
      some (PairSweep.upstream L (PairSweep.circuitConsumerMemory
        (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit) L
        ((finCongr hcount).trans (PairSweep.consumerOrder _)) rest) wire k) := by
  dsimp only
  set D := augmentedDag emit addr sel cmp family alu w n t p s advice dst
  have hV := augmentedDagSlice_valid emit addr sel cmp family alu w n t p s.pc dst hfit
    advice.length 0 (advice.map (·.1.val)) (advice.map (·.2.val))
  change D.ChildrenEarlier ∧ D.WiresBounded ∧ D.root < D.nodes.length ∧ _ at hV
  have hR := augmentedDag_realizes emit addr sel cmp family alu w n t p s advice dst hfit
  have hK := D.cache_valid
  have hInv := buildAugmentedGraphRaw_invariants hr ht hfit hV.1 hV.2.1 hK (D := D) rfl
  have his := upstreamWith_isSome hV.2.2.1 hInv.1 hInv.2 hrem (wireCount := L.wireCount)
    (w := wire) (k := k)
  rcases Option.isSome_iff_exists.1 his with ⟨u, hu⟩
  rw [hu, upstreamWith_eq hV.1 hV.2.1 hK hR hcount rest hk hu]

/-- Exact agreement of `terminalPortWith` on `augmentedDag` with `PairSweep.upstream` at `L.count`,
at `budget = 4` and polynomial `rem = augRemBound`. -/
theorem augmentedDag_terminalPort_eq (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    {L : PairSweep.Layout}
    (hcount : L.count = (PairSweep.orderedConsumers
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit)).length)
    (rest : ℕ → ℕ) {rem wire : ℕ}
    (hrem : augRemBound
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth r (w + 1) s.pc t) p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)) (writerInstructions dst))
      r w n t s.pc advice.length ≤ rem) :
    let D := augmentedDag emit addr sel cmp family alu w n t p s advice dst
    (D.terminalPortWith D.cache D.allGates 4 rem D.root L.wireCount wire).1 =
      some (PairSweep.upstream L (PairSweep.circuitConsumerMemory
        (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit) L
        ((finCongr hcount).trans (PairSweep.consumerOrder _)) rest) wire L.count) := by
  dsimp only
  set D := augmentedDag emit addr sel cmp family alu w n t p s advice dst
  have hV := augmentedDagSlice_valid emit addr sel cmp family alu w n t p s.pc dst hfit
    advice.length 0 (advice.map (·.1.val)) (advice.map (·.2.val))
  change D.ChildrenEarlier ∧ D.WiresBounded ∧ D.root < D.nodes.length ∧ _ at hV
  have hR := augmentedDag_realizes emit addr sel cmp family alu w n t p s advice dst hfit
  have hK := D.cache_valid
  have hInv := buildAugmentedGraphRaw_invariants hr ht hfit hV.1 hV.2.1 hK (D := D) rfl
  have his := terminalPortWith_isSome hV.2.2.1 hInv.1 hInv.2 hrem (wireCount := L.wireCount)
    (w := wire)
  rcases Option.isSome_iff_exists.1 his with ⟨u, hu⟩
  rw [hu, terminalPortWith_eq hV.1 hV.2.1 hK hR hcount rest hu]

/-- Exact agreement of `pairWordsWith` on `augmentedDag` with `PairSweep.pairWords` at `budget = 4`
and polynomial `rem = augRemBound`. -/
theorem augmentedDag_pairWords_eq (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (hr : 1 ≤ r) (ht : 2 ≤ t) (hfit : WriterFits r (w + 1) n t)
    {L : PairSweep.Layout}
    (hcount : L.count = (PairSweep.orderedConsumers
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit)).length)
    (rest : ℕ → ℕ) {rem k : ℕ} (hk : k < L.count)
    (hrem : augRemBound
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth r (w + 1) s.pc t) p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (RowAdjacency.busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)) (writerInstructions dst))
      r w n t s.pc advice.length ≤ rem) :
    let D := augmentedDag emit addr sel cmp family alu w n t p s advice dst
    let inp := (PublicClock.clockWidth (OutputBuses.rowWidth r (RowAdjacency.busWidth r (w + 1)
      s.pc t)) ((w + 1) + 1) t + PublicClock.clockWidth (OutputBuses.rowWidth 40
      (RowAdjacency.busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))) ((w + 1) + 1)
      (writerTicks (w + 1) n t)) + Jobs.Writer.StreamPipeline.bitCount (w + 1) n t
    (D.pairWordsWith D.cache D.allGates 4 rem inp D.root L.wireCount k).1 =
      some (PairSweep.pairWords L (PairSweep.circuitConsumerMemory
        (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit) L
        ((finCongr hcount).trans (PairSweep.consumerOrder _)) rest) k) := by
  dsimp only
  set D := augmentedDag emit addr sel cmp family alu w n t p s advice dst
  have hV := augmentedDagSlice_valid emit addr sel cmp family alu w n t p s.pc dst hfit
    advice.length 0 (advice.map (·.1.val)) (advice.map (·.2.val))
  change D.ChildrenEarlier ∧ D.WiresBounded ∧ D.root < D.nodes.length ∧ _ at hV
  have hR := augmentedDag_realizes emit addr sel cmp family alu w n t p s advice dst hfit
  have hK := D.cache_valid
  have hInv := buildAugmentedGraphRaw_invariants hr ht hfit hV.1 hV.2.1 hK (D := D) rfl
  have hk' : k < D.cache.arity D.root + D.cache.outputCount D.root := by
    rw [cacheArity hK D.root, (hK D.root).2.1, ← consumerCount_eq D,
      consumerCount_eq_length hR, ← hcount]
    exact hk
  have his := pairWordsWith_isSome hV.1 hK hR hV.2.2.1 hInv.1 hInv.2 hrem (wireCount := L.wireCount)
    hk'
  rcases Option.isSome_iff_exists.1 his with ⟨vec, hvec⟩
  rw [hvec, pairWordsWith_eq hV.1 hV.2.1 hK hR hV.2.2.1 hcount rest hk hvec]

end Cslib.WordRAM.RegisterTrace.Compiler
