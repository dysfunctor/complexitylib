/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalFixedVerifier
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalRoom
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.AugmentedGraphReservation
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawColumn
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CharTwoColumnResources
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalAdmissionBounds
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalDirectoryGather
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalWindowGather
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalEncPrimitives
import all CslibFrontier.Computability.WordRAM.Trace.EventOutput
import CslibFrontier.Computability.Circuit.Arithmetic.Power
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.CircuitBound

/-! # Size and time bounds for the diagonal verifier windows and static tables -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables

/-! ### Monotonicity and telescoping bounds for `computeRangesSpec` -/

theorem findLeafRec_zero (tbl : List (ℕ × ℕ)) : findLeafRec tbl 0 = 0 := by
  induction tbl with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨wL, wR⟩
    simp only [findLeafRec, Nat.zero_le, ↓reduceIte, ih]

theorem findLeafRec_mono (tbl : List (ℕ × ℕ)) {g₁ g₂ : ℕ} (h : g₁ ≤ g₂) :
    findLeafRec tbl g₁ ≤ findLeafRec tbl g₂ := by
  induction tbl generalizing g₁ g₂ with
  | nil =>
    simp only [findLeafRec]
    split_ifs <;> omega
  | cons p rest ih =>
    rcases p with ⟨wL, wR⟩
    simp only [findLeafRec]
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact ih h
    · exact (findLeafRec_le rest g₁).trans (Nat.le_add_right _ _)
    · exact (findLeafRec_le rest g₁).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    · omega
    · exact Nat.add_le_add_left (ih (by omega)) _
    · have hle := findLeafRec_le rest (g₁ - wL)
      rw [pow_succ, Nat.mul_two]
      omega
    · omega
    · omega
    · exact le_rfl

/-- Charge each lane to the increase of a bounded cursor over `K` lanes, plus fixed overhead.
Splitting the same prefix at `K` and at `N` leaves only the last `K` cursor values to pay for. -/
private theorem sum_lane_cost_le (f : ℕ → ℕ) (B K N overhead : ℕ) (cost : ℕ → ℕ)
    (hB : ∀ i, f i ≤ B) (h : ∀ i, cost i + f i ≤ f (i + K) + overhead) :
    (∑ i : Fin N, cost i.val) ≤ K * B + overhead * N := by
  rw [Fin.sum_univ_eq_sum_range cost]
  have hsum := Finset.sum_le_sum (s := Finset.range N) (fun i _ => h i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Nat.add_comm _ K, Nat.mul_comm N] at hsum
  have hsplit := Finset.sum_range_add f K N
  rw [Nat.add_comm K N, Finset.sum_range_add] at hsplit
  have htail := Finset.sum_le_card_nsmul (Finset.range K) (fun i => f (N + i)) B
    (fun i _ => hB _)
  rw [Finset.card_range, smul_eq_mul] at htail
  omega

/-- Step-`K` telescoping bound on a monotone function `f : ℕ → ℕ` bounded by `B`:
`∑_{i < N} (f (i + K) - f i) ≤ K * B`. -/
theorem sum_sub_step_le (f : ℕ → ℕ) (B K N : ℕ) (hMono : Monotone f) (hB : ∀ i, f i ≤ B) :
    (∑ i : Fin N, (f (i.val + K) - f i.val)) ≤ K * B := by
  simpa using sum_lane_cost_le f B K N 0 (fun i => f (i + K) - f i) hB
    (fun i => by rw [Nat.sub_add_cancel (hMono (Nat.le_add_right ..)), Nat.add_zero])

-- Consecutive lanes partition the literal interval, with empty windows in the padding.
private def laneFirst (c : WindowCfg) (i : ℕ) := min c.mLit (i * c.twoLow - c.pad)

private def laneCount (c : WindowCfg) (i : ℕ) :=
  min c.mLit (i * c.twoLow + c.twoLow - c.pad) - laneFirst c i

private theorem laneFirst_mono (c : WindowCfg) : Monotone (laneFirst c) :=
  fun _ _ h => min_le_min_left _ (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ h) _)

private theorem laneFirst_add_count (c : WindowCfg) (i : ℕ) :
    laneFirst c i + laneCount c i = laneFirst c (i + 1) := by
  rw [laneCount, ← Nat.succ_mul]
  exact Nat.add_sub_of_le (laneFirst_mono c (Nat.le_succ i))

/-- Telescoping bound on the sum of `lenL` (Band-1 advice link slice lengths) across all `N`
lanes. -/
theorem sum_computeRanges_lenL_le (c : WindowCfg) (argTbl gateTbl : List (ℕ × ℕ)) (N : ℕ) :
    (∑ ℓ : Fin N,
      let (_, _, _, lenL, _, _, _, _) := computeRangesSpec c argTbl gateTbl ℓ.val
      lenL) ≤ c.adviceLen + 4 * N := by
  let start (i : ℕ) := laneFirst c i / 8 - c.kOff + 1
  let stop (i : ℕ) := laneFirst c i / 8 +
    ((laneFirst c i + laneCount c i + 7) / 8 - laneFirst c i / 8) - c.kOff
  let cursor (i : ℕ) :=
    min c.adviceLen (2 * (findLeafRec argTbl (start i) - 2) - c.zPad)
  let cost (i : ℕ) :=
    min c.adviceLen (2 * findLeafRec argTbl (stop i) - c.zPad) - cursor i
  change (∑ i : Fin N, cost i.val) ≤ _
  refine (sum_lane_cost_le cursor c.adviceLen 1 N 4 cost (fun _ => min_le_left ..) ?_).trans_eq
    (by rw [one_mul])
  intro i
  have mono : laneFirst c i ≤ laneFirst c (i + 1) := laneFirst_mono c (Nat.le_succ i)
  have lower := findLeafRec_mono argTbl (show start i ≤ start (i + 1) by
    dsimp only [start]
    omega)
  have upper := findLeafRec_mono argTbl (show stop i ≤ start (i + 1) by
    dsimp only [start, stop]
    rw [laneFirst_add_count]
    omega)
  dsimp only [cost, cursor]
  omega

/-- Telescoping bound on the sum of `qLen` (query slice lengths) across all `N` lanes. -/
theorem sum_computeRanges_qLen_le (c : WindowCfg) (argTbl gateTbl : List (ℕ × ℕ)) (N : ℕ) :
    (∑ ℓ : Fin N,
      let (_, _, _, _, _, _, _, qLen) := computeRangesSpec c argTbl gateTbl ℓ.val
      qLen) ≤ c.qSpan := by
  let pos (i : ℕ) := min (laneFirst c i) (c.qBase + c.qSpan) - c.qBase
  have mono : Monotone pos := fun _ _ h =>
    Nat.sub_le_sub_right (min_le_min_right _ (laneFirst_mono c h)) _
  have bounded (i : ℕ) : pos i ≤ c.qSpan := by
    dsimp only [pos]
    omega
  refine (Finset.sum_le_sum ?_).trans
    ((sum_sub_step_le pos _ 1 N mono bounded).trans_eq (Nat.one_mul _))
  intro i _
  change min (laneFirst c i.val + laneCount c i.val) (c.qBase + c.qSpan) -
      max (laneFirst c i.val) c.qBase ≤ pos (i.val + 1) - pos i.val
  rw [laneFirst_add_count]
  dsimp only [pos]
  omega

/-- The Band-5 advice slices telescope in steps of `nVal` lanes. This gives
`nVal * adviceLen + 2 * N`, within the budget used by the verifier. -/
theorem sum_computeRanges_lenG_le (c : WindowCfg) (argTbl gateTbl : List (ℕ × ℕ)) (N : ℕ)
    (hn : 4096 ≤ c.nVal) (hTwoLow : 1 ≤ c.twoLow) (hGOff : c.twoLow + 1 ≤ c.gOff) :
    (∑ ℓ : Fin N,
      let (_, _, _, _, _, lenG, _, _) := computeRangesSpec c argTbl gateTbl ℓ.val
      lenG) ≤ (6 * c.nVal + 144) * c.adviceLen + 2 * N := by
  let first := laneFirst c
  let count := laneCount c
  let gate (i : ℕ) := vertBound c.litBase c.nVal c.headLen (first i) - c.inputs
  let base (i : ℕ) :=
    min c.adviceLen (2 * (findLeafRec gateTbl (gate i - c.gOff + 1) - 1) - c.zPad)
  let stop (i : ℕ) :=
    min c.adviceLen (2 * findLeafRec gateTbl (gate i + (count i + 1) - c.gOff) - c.zPad)
  -- Charge a lane crossing the final literal to all remaining advice. Before the first
  -- circuit gate there is no charge, even when the table begins with empty leaves.
  let cursor (i : ℕ) :=
    if first i = c.mLit then c.adviceLen else if gate i = 0 then 0 else base i
  have bounded (i : ℕ) : cursor i ≤ c.adviceLen := by
    unfold cursor base
    split_ifs <;> omega
  have slice (i j : ℕ) (h : gate i + count i ≤ gate j) :
      stop i - base i + base i ≤ base j + 2 := by
    have hLo := findLeafRec_mono gateTbl
      (show gate i - c.gOff + 1 ≤ gate j - c.gOff + 1 by omega)
    have hHi := findLeafRec_mono gateTbl
      (show gate i + (count i + 1) - c.gOff ≤ gate j - c.gOff + 1 by omega)
    dsimp only [stop, base]
    omega
  have countLe (i : ℕ) : count i ≤ c.twoLow := by
    dsimp only [count, laneCount, laneFirst]
    omega
  -- Moving by nVal lanes advances exactly twoLow rows, preserving the within-row
  -- remainder. Every full row supplies at least one vertex.
  have advance (i : ℕ) (hg : gate i ≠ 0) (hl : first (i + c.nVal) ≠ c.mLit) :
      gate i + count i ≤ gate (i + c.nVal) := by
    have firstPos : c.litBase < first i := by
      by_contra! h
      exact hg (by simp [gate, vertBound, Nat.sub_eq_zero_of_le h])
    have shift : first (i + c.nVal) - c.litBase =
        first i - c.litBase + c.nVal * c.twoLow := by
      dsimp only [first, laneFirst] at hl firstPos ⊢
      rw [Nat.add_mul] at hl ⊢
      omega
    have step : vertBound c.litBase c.nVal c.headLen (first (i + c.nVal)) =
        vertBound c.litBase c.nVal c.headLen (first i) + c.twoLow * (c.nVal / 24) := by
      unfold vertBound
      dsimp only
      rw [shift, Nat.add_mul_div_left _ _ (by omega), Nat.add_mul_mod_self_left, Nat.add_mul]
      omega
    have hcount := countLe i
    have hgain : c.twoLow ≤ c.twoLow * (c.nVal / 24) :=
      Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [gate] at hg ⊢
    omega
  change (∑ i : Fin N, (stop i.val - base i.val)) ≤ _
  refine (sum_lane_cost_le cursor c.adviceLen c.nVal N 2 (fun i => stop i - base i)
    bounded ?_).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
  intro i
  by_cases done : first i = c.mLit
  · have empty : count i = 0 := Nat.sub_eq_zero_of_le ((min_le_left ..).trans done.ge)
    have h := slice i i (by omega)
    have later : first (i + c.nVal) = c.mLit :=
      le_antisymm (min_le_left ..) (done.ge.trans (laneFirst_mono c (Nat.le_add_right ..)))
    rw [show cursor i = c.adviceLen from ite_eq_left done,
      show cursor (i + c.nVal) = c.adviceLen from ite_eq_left later]
    omega
  rw [show cursor i = _ from ite_eq_right done]
  by_cases hg : gate i = 0
  · have hcount := countLe i
    have empty : gate i + (count i + 1) - c.gOff = 0 := by omega
    rw [ite_eq_left hg]
    simp [stop, empty, findLeafRec_zero]
  rw [ite_eq_right hg]
  by_cases hl : first (i + c.nVal) = c.mLit
  · rw [show cursor (i + c.nVal) = c.adviceLen from ite_eq_left hl]
    dsimp only [stop, base]
    omega
  have step := advance i hg hl
  have pos : gate (i + c.nVal) ≠ 0 := by omega
  rw [show cursor (i + c.nVal) = base (i + c.nVal) by simp [cursor, hl, pos]]
  exact slice _ _ step

/-! ### Lower bound `t ≤ gOff` from `EventOutput.circuitry` -/

/-- With a nonempty status bus, the all-true input has nonzero status, so the leading
event bit is false. A circuit of size zero could only copy a true input bit. -/
theorem eventOutput_circuit_size_pos (emit : EventOutput.Family) {w k : ℕ} (hk : 1 ≤ k) :
    1 ≤ (emit.circuitry w k).size := by
  let x : BitString (k + OutputBuses.packetWidth w) := fun _ => true
  have status : ofBits ((List.ofFn x).take k) ≠ 0 := by
    rw [show List.ofFn x = List.replicate (k + OutputBuses.packetWidth w) true from
      List.ofFn_const _ _, List.take_replicate, min_eq_left (Nat.le_add_right ..)]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simp [List.replicate_succ, ofBits]
  have hOut : 0 < EventOutput.outputWidth w := Nat.succ_pos _
  let o : Fin (EventOutput.outputWidth w) := ⟨0, hOut⟩
  have inactive : (emit.circuitry w k).eval Cslib.Circuits.Boolean.interpretation x o = false := by
    have h := congrArg (fun l => l[0]?) (emit.correct w k x)
    simpa only [o, List.getElem?_ofFn, dite_eq_left hOut, EventOutput.runTape, EventOutput.format,
      status, ↓reduceIte, show (0 : ℕ) ≠ 6 by decide, show (0 : ℕ) ≠ 8 by decide,
      EventOutput.encoded, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] using h
  cases h : (emit.circuitry w k).outputs o with
  | input j =>
    simp [Cslib.Circuits.Circuit.eval, h, Cslib.Circuits.Program.trace_input, x] at inactive
  | gate g => exact Nat.zero_lt_of_lt g.isLt

/-- Lower bound `t ≤ (mkWindowCfg ...).gOff` for any valid `EventOutput.Family`. -/
theorem t_le_mkWindowCfg_gOff
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Jobs.Instruction .exact rV)) (pc : ℕ) (dst : Fin 23)
    (checker : Desc) (adviceLen R sz hLanes low clock mLit
      winConstPtr winConstLen argTblPtr gateTblPtr mBase : ℕ)
    (hfit : WriterFits rV (w + 1) n t) :
    t ≤ (mkWindowCfg emit addr sel cmp family alu w n t p pc dst checker adviceLen R sz hLanes
      low clock mLit winConstPtr winConstLen argTblPtr gateTblPtr mBase).gOff := by
  let W := w + 1
  let kOrig := RowAdjacency.busWidth rV W pc t
  let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
  let origClock := augmentedDagAdviceSubIdx t p - 3
  change t ≤ D0.cache.size origClock + 2
  by_cases ht : 2 ≤ t
  case neg => omega
  -- Slice locality identifies the original clock node independently of the advice.
  have clock : D0.Realizes origClock (EventOutput.circuitry emit addr sel cmp family alu W
      kOrig t (PublicBuses.word_le_busWidth rV W pc t) p) := by
    exact (augmentedDagSlice_clock_trace emit addr sel cmp family alu w n t p pc dst ht
      hfit adviceLen 0 [] []).1
  have hCacheSize : D0.cache.size origClock =
      (EventOutput.circuitry emit addr sel cmp family alu W kOrig t
        (PublicBuses.word_le_busWidth rV W pc t) p).size := by
    rw [(Cslib.Circuits.Boolean.Dag.cache_valid _ origClock).1, clock.code]
    simp only [Cslib.Circuits.Circuit.code, Cslib.Circuits.Program.code_eq_ofFn_lines,
      List.length_ofFn]
  have hSize : t ≤ (EventOutput.circuitry emit addr sel cmp family alu W kOrig t
      (PublicBuses.word_le_busWidth rV W pc t) p).size := by
    have hk1 : 1 ≤ kOrig := le_trans (Nat.succ_pos w) (PublicBuses.word_le_busWidth rV W pc t)
    have hEmit1 : 1 ≤ (emit.circuitry W kOrig).size := eventOutput_circuit_size_pos emit hk1
    have hComp : 1 ≤ (EventOutput.emitRow emit rV W kOrig).size := by
      unfold EventOutput.emitRow
      rw [Cslib.Circuits.Circuit.size_comp]
      omega
    unfold EventOutput.circuitry EventOutput.bindEvents
    rw [Cslib.Circuits.Circuit.size_comp, Cslib.Circuits.Circuit.size_append,
      Cslib.Circuits.Circuit.size_replicate, Cslib.Circuits.Circuit.size_replicate]
    have hMul := Nat.le_mul_of_pos_right t hComp
    omega
  exact (hSize.trans_eq hCacheSize.symm).trans (Nat.le_add_right ..)

/-! ### Orbit window fiber sum and linear bounds for gathering, issuing, and storage -/

/-- Summing any cost `f : Option FreeWindowParams → ℕ` across all `(b, s)` orbits and all
`windowParams` entries of `orbitLocalJobLane` collapses via `owner_eq_orbitSeedBits` to the sum
over all `2 ^ h` cursor-zero lanes `ℓ` plus `(h - 1) * 2 ^ h` copies of `f none`. -/
theorem sum_orbitLocalJobLane_windowParams
    {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} [IndexedTables T] (v : T.Valid) {r depth : ℕ}
    {hhigh : 2 ≤ T.inputLanes r depth}
    {N : (paddedButterflyLevel (h := T.inputLanes r depth) hhigh T.degree).Network K}
    {I : Type} {F : I → Level (T.outputBases depth (T.inputLanes r depth)) T.degree r}
    {M : (i : I) → (F i).Network K}
    {paths : (i : I) → VertexIteration T r depth (paddedButterflyLevel hhigh T.degree) (F i)}
    {dec : SelectionDecoder (T.IterationTape r depth (T.inputLanes r depth)) I}
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (hd : T.IterationDecision v r depth (paddedButterflyLevel hhigh T.degree) N I F M paths dec)
    (hN : ∀ s a, N.width (shiftNum (T.iterationLaneEmbed r depth s) a) = N.width a)
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
    (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (checker : Desc) (R wc sz low clock m_lit : ℕ)
    (ν : Param (n * 2) sz n →₀ ℕ) (j : I) (f : Option FreeWindowParams → ℕ) :
    let h := T.inputLanes r depth
    let win (ℓ : ℕ) := freeWindowForLane emit addr sel cmp family alu w n t p pc origStartRow
      adviceV dst checker R wc sz h low clock m_lit ν ℓ
    (∑ x : NumberedPosition (T.outputBases depth h) r,
      ((orbitLocalJobLane v fixed emit addr sel cmp family alu w n t p pc origStartRow adviceV dst
        checker R wc sz low clock m_lit ν (paths j).layouts x).windowParams.map f).sum) =
      (∑ ℓ : Fin (2 ^ h), f (some (win ℓ.val))) + (h - 1) * 2 ^ h * f none := by
  intro h win
  have hFiber : ∀ x : NumberedPosition (T.outputBases depth h) r,
      ((orbitLocalJobLane v fixed emit addr sel cmp family alu w n t p pc origStartRow adviceV dst
        checker R wc sz low clock m_lit ν (paths j).layouts x).windowParams.map f).sum =
      ∑ u : {u : NumberedPosition h h // (paths j).place u = x},
        f (if u.val.1.val = 0 then some (win (BitString.equivFin h u.val.2).val) else none) := by
    intro x
    set seeds := orbitSeedBits canonicalOrders v fixed x.1
      (BitString.lsbValue (layoutBits (paths j).layouts))
    set shift := List.ofFn (T.iterationLaneEmbed r depth x.2)
    let g : ℕ × List Bool → Option FreeWindowParams := fun seed =>
      if seed.1 = 0 then some (win (BitString.lsbValue (laneXor seed.2 shift))) else none
    have hLen : seeds.length =
        (summandBundle canonicalOrders v fixed j x).data.recipe.oldOut.length := by
      simp only [seeds, orbitSeedBits, ownerSeedBits, List.length_map]
      exact length_orbitSeeds canonicalOrders v fixed hd hN j x
    change ((seeds.map g).map f).sum = _
    let eOwn : {u : NumberedPosition h h // (paths j).place u = x} ≃ Fin seeds.length :=
      (summandBundle canonicalOrders v fixed j x).owners.trans (finCongr hLen.symm)
    rw [List.map_map, ← Fin.sum_univ_fun_getElem, ← Equiv.sum_comp eOwn]
    refine Finset.sum_congr rfl fun u _ => ?_
    obtain ⟨hLt, hCur, hXor⟩ := owner_eq_orbitSeedBits canonicalOrders v fixed hd hN j x u
    rw [List.getD_eq_getElem seeds (0, []) hLt] at hCur hXor
    simp only [Function.comp_apply, eOwn, Equiv.trans_apply, finCongr_apply, Fin.val_cast, g]
    rw [hCur, hXor, BitString.lsbValue_ofFn]
  simp_rw [hFiber]
  rw [Fintype.sum_fiberwise
    (g := (paths j).place)
    (f := fun u : NumberedPosition h h =>
      f (if u.1.val = 0 then some (win (BitString.equivFin h u.2).val) else none))]
  rw [Fintype.sum_prod_type]
  have hhPos : 0 < h := by omega
  let c0 : Fin h := ⟨0, hhPos⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c0)]
  congr 1
  · simp only [c0, ↓reduceIte]
    exact Fintype.sum_equiv (BitString.equivFin h) _ _ fun b => rfl
  · have hOther : ∀ c ∈ Finset.univ.erase c0,
        (∑ b : BitString h,
          f (if c.val = 0 then some (win (BitString.equivFin h b).val) else none)) =
        2 ^ h * f none := by
      intro c hc
      have hne : c.val ≠ 0 := by
        intro h0
        exact (Finset.mem_erase.mp hc).1 (Fin.ext h0)
      simp only [hne, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_congr rfl hOther, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Nat.mul_assoc]

/-! ### Per-window encoding length and `WriteFreeWindow` tick bounds -/

private theorem encList_encNat_length (xs : List ℕ) :
    (Cslib.Encoding.encList Cslib.Encoding.encNat xs).length =
      (xs.map fun v => 2 * v.bits.length + 1).sum := by
  induction xs with
  | nil => rfl
  | cons x l ih =>
    simp only [Cslib.Encoding.encList_cons, List.length_append, Cslib.Encoding.length_delimit,
      Cslib.Encoding.encNat_apply, List.map_cons, List.sum_cons, ih]

private theorem sum_map_bits_le {xs : List ℕ} {B a b : ℕ} (hB : ∀ v ∈ xs, v.bits.length ≤ B) :
    (xs.map fun v => a * v.bits.length + b).sum ≤ xs.length * (a * B + b) := by
  exact Cslib.Tactic.CircuitBound.sum_map_le_length_mul fun v hv =>
    Nat.add_le_add_right (Nat.mul_le_mul_left a (hB v hv)) b

/-- Linear bound on `(eFreeWindowParamsBin win).length` in terms of `lenL`, `lenG`, `qLen`, and a
uniform bit-width bound `B`. -/
theorem eFreeWindowParamsBin_length_le (win : FreeWindowParams) (prefLen B lenL lenG qLen : ℕ)
    (hPref : (freeWindowConstPrefix win.w win.n win.t win.pc win.origStartRow win.adviceLen
      win.R win.sz win.wc).length = prefLen)
    (hFirst : win.first.bits.length ≤ B) (hCount : win.count.bits.length ≤ B)
    (hBaseL : win.baseL.bits.length ≤ B) (hBaseG : win.baseG.bits.length ≤ B)
    (hAL : win.addrsL.length ≤ lenL) (hVL : win.valsL.length ≤ lenL)
    (hAG : win.addrsG.length ≤ lenG) (hVG : win.valsG.length ≤ lenG)
    (hQ : win.querySlice.length ≤ qLen)
    (hALb : ∀ v ∈ win.addrsL, v.bits.length ≤ B) (hVLb : ∀ v ∈ win.valsL, v.bits.length ≤ B)
    (hAGb : ∀ v ∈ win.addrsG, v.bits.length ≤ B) (hVGb : ∀ v ∈ win.valsG, v.bits.length ≤ B)
    (hQb : ∀ v ∈ win.querySlice, v.bits.length ≤ B) :
    (eFreeWindowParamsBin win).length ≤
      prefLen + 8 * B + 12 + (8 * B + 4) * (lenL + lenG) + (2 * B + 1) * qLen := by
  rw [eFreeWindowParamsBin_eq]
  simp only [List.length_append, hPref, Cslib.Encoding.length_delimit, Cslib.Encoding.encNat_apply,
    encList_encNat_length]
  have h1 := (sum_map_bits_le (a := 2) (b := 1) hALb).trans (Nat.mul_le_mul_right _ hAL)
  have h2 := (sum_map_bits_le (a := 2) (b := 1) hVLb).trans (Nat.mul_le_mul_right _ hVL)
  have h3 := (sum_map_bits_le (a := 2) (b := 1) hAGb).trans (Nat.mul_le_mul_right _ hAG)
  have h4 := (sum_map_bits_le (a := 2) (b := 1) hVGb).trans (Nat.mul_le_mul_right _ hVG)
  have h5 := (sum_map_bits_le (a := 2) (b := 1) hQb).trans (Nat.mul_le_mul_right _ hQ)
  have hMul : (8 * B + 4) * (lenL + lenG) =
      2 * (lenL * (2 * B + 1)) + 2 * (lenL * (2 * B + 1)) +
      2 * (lenG * (2 * B + 1)) + 2 * (lenG * (2 * B + 1)) := by ring
  have hQMul : (2 * B + 1) * qLen = qLen * (2 * B + 1) := Nat.mul_comm ..
  omega

/-- Linear bound on `WriteFreeWindow.ticks dSub1 prefLen win` in terms of `dSub1`, `prefLen`,
`lenL`, `lenG`, `qLen`, and a uniform bit-width bound `B`. -/
theorem writeFreeWindow_ticks_le (dSub1 prefLen B lenL lenG qLen : ℕ) (win : FreeWindowParams)
    (hFirst : win.first.bits.length ≤ B) (hCount : win.count.bits.length ≤ B)
    (hBaseL : win.baseL.bits.length ≤ B) (hBaseG : win.baseG.bits.length ≤ B)
    (hAL : win.addrsL.length ≤ lenL) (hVL : win.valsL.length ≤ lenL)
    (hAG : win.addrsG.length ≤ lenG) (hVG : win.valsG.length ≤ lenG)
    (hQ : win.querySlice.length ≤ qLen)
    (hProgL : ∀ v ∈ List.range' win.baseL win.addrsL.length, v.bits.length ≤ B)
    (hVLb : ∀ v ∈ win.valsL, v.bits.length ≤ B)
    (hProgG : ∀ v ∈ List.range' win.baseG win.addrsG.length, v.bits.length ≤ B)
    (hVGb : ∀ v ∈ win.valsG, v.bits.length ≤ B)
    (hQb : ∀ v ∈ win.querySlice, v.bits.length ≤ B) :
    WriteFreeWindow.ticks dSub1 prefLen win ≤
      68 * dSub1 + 7 * prefLen + 32 * B + 460 +
        (24 * B + 22) * (lenL + lenG) + (8 * B + 9) * qLen := by
  unfold WriteFreeWindow.ticks ComputeWindowRanges.ticks EmitFreeWindow.ticks
    CopyBits.ticks WriteDelimitNat.ticks WriteDelimitListNatProg.ticks
    WriteDelimitListNatMem.ticks WriteEncListNatMem.ticks
  have h1 : ((List.range' win.baseL win.addrsL.length).map
      fun v => 12 * v.bits.length + 11).sum ≤ lenL * (12 * B + 11) := by
    have h := sum_map_bits_le (a := 12) (b := 11) hProgL
    rw [List.length_range'] at h
    exact h.trans (Nat.mul_le_mul_right _ hAL)
  have h2 := (sum_map_bits_le (a := 12) (b := 11) hVLb).trans (Nat.mul_le_mul_right _ hVL)
  have h3 : ((List.range' win.baseG win.addrsG.length).map
      fun v => 12 * v.bits.length + 11).sum ≤ lenG * (12 * B + 11) := by
    have h := sum_map_bits_le (a := 12) (b := 11) hProgG
    rw [List.length_range'] at h
    exact h.trans (Nat.mul_le_mul_right _ hAG)
  have h4 := (sum_map_bits_le (a := 12) (b := 11) hVGb).trans (Nat.mul_le_mul_right _ hVG)
  have h5 := (sum_map_bits_le (a := 8) (b := 9) hQb).trans (Nat.mul_le_mul_right _ hQ)
  have hMul : (24 * B + 22) * (lenL + lenG) =
      lenL * (12 * B + 11) + lenL * (12 * B + 11) +
      lenG * (12 * B + 11) + lenG * (12 * B + 11) := by ring
  have hQMul : (8 * B + 9) * qLen = qLen * (8 * B + 9) := Nat.mul_comm ..
  omega

private theorem eLocalJobLane_length (lane : LocalJobLane) :
    (eLocalJobLane lane).length =
      2 * lane.shift.length + 1 +
        (lane.windowParams.map fun ow =>
          match ow with
          | none => 1
          | some win => 2 * (eFreeWindowParamsBin win).length + 3).sum := by
  rw [eLocalJobLane_eq, List.length_append, Cslib.Encoding.length_delimit, List.length_flatMap]
  congr 2
  apply List.map_congr_left
  intro ow _
  cases ow with
  | none => rfl
  | some win =>
    simp only [List.length_append, List.length_cons, List.length_nil, Cslib.Encoding.length_delimit]
    omega

/-- Linear bound on `LocalDirectoryGather.totalTicks` separating uniform per-vertex costs from the
orbit-wide sum over all `windowParams` entries. -/
theorem localDirectoryGather_totalTicks_le (gcfg : GatherCfg) (wcfg : WindowCfg) (prefLen : ℕ)
    (hTwoPow : gcfg.twoPowR = 2 ^ gcfg.rVal)
    (baseEntries : Fin gcfg.outB → BaseEntry)
    (haloEntries : Fin gcfg.outB → List (ℕ × ℕ × ℕ))
    (recvEntries : Fin gcfg.outB → List (ℕ × ℕ))
    (wps : Fin gcfg.outB → BitString gcfg.rVal → List (Option FreeWindowParams))
    (wFn : ℕ → ℕ)
    (baseMax haloMax recvLenMax : ℕ)
    (hBase : ∀ b, (baseEntries b).baseTagLen ≤ baseMax)
    (hHalo : ∀ b, (haloEntries b).length ≤ haloMax)
    (hRecvL : ∀ b, (recvEntries b).length ≤ recvLenMax) :
    let J := gcfg.outB * 2 ^ gcfg.rVal
    let winCost (ow : Option FreeWindowParams) : ℕ :=
      WriteLocalJobLane.seedTicks wcfg.dSub1 prefLen ow +
        match ow with
        | none => 17
        | some win => 34 * (eFreeWindowParamsBin win).length + 51
    LocalDirectoryGather.totalTicks gcfg wcfg prefLen hTwoPow baseEntries haloEntries recvEntries
        wps wFn ≤
      22 + 8 * gcfg.outB +
        J * (41 * gcfg.prefZeros + 43 * gcfg.rVal + 7 * baseMax + 16 * haloMax +
          recvLenMax * (7 * gcfg.qDir + 36) + 190) +
        7 * (∑ x : Fin gcfg.outB × BitString gcfg.rVal,
          ((recvEntries x.1).map fun e =>
            wFn (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal x.2).val))).sum) +
        ∑ x : Fin gcfg.outB × BitString gcfg.rVal, ((wps x.1 x.2).map winCost).sum := by
  intro J winCost
  set C := 41 * gcfg.prefZeros + 43 * gcfg.rVal + 7 * baseMax + 16 * haloMax +
    recvLenMax * (7 * gcfg.qDir + 36) + 190
  -- Reindex each row first, so the slot estimate and the final sum use the same seeds.
  let cost (b : Fin gcfg.outB) (s : BitString gcfg.rVal) :=
    C + 7 * ((recvEntries b).map fun e =>
        wFn (e.1 + (e.2 ^^^ (BitString.equivFin gcfg.rVal s).val))).sum +
      ((wps b s).map winCost).sum
  have row (b : Fin gcfg.outB) :
      ((List.range gcfg.twoPowR).map (LocalDirectoryGather.slotTicks gcfg wcfg prefLen
        hTwoPow baseEntries haloEntries recvEntries wps wFn b)).sum ≤
        ∑ s, cost b s := by
    let e : Fin gcfg.twoPowR ≃ BitString gcfg.rVal :=
      (finCongr hTwoPow).trans (BitString.equivFin gcfg.rVal).symm
    rw [List.sum_map_range, ← Equiv.sum_comp e]
    refine Finset.sum_le_sum fun k _ => ?_
    have hk : (BitString.equivFin gcfg.rVal (e k)).val = k.val := by
      simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply, Fin.val_cast]
    dsimp only [cost]
    rw [hk]
    simp only [LocalDirectoryGather.slotTicks, dite_eq_left k.isLt, LocalDirectoryGather.jobTicks,
      WriteLocalJobLane.ticks, WriteShiftDelim.ticks, CopyBits.ticks, CopyDelimitedBits.ticks,
      GatherHalo.ticks, GatherRecv.ticks, eLocalJobLane_length, List.length_append,
      List.length_replicate, List.length_ofFn]
    have hRecvSum (l : List ℕ) :
        (l.map fun len => 7 * gcfg.qDir + 7 * len + 36).sum =
          l.length * (7 * gcfg.qDir + 36) + 7 * l.sum := by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
    rw [hRecvSum, List.length_map]
    have hRecv := Nat.mul_le_mul_right (7 * gcfg.qDir + 36) (hRecvL b)
    have hWinSplit :
        ((wps b (e k)).map (WriteLocalJobLane.seedTicks wcfg.dSub1 prefLen)).sum +
          17 * ((wps b (e k)).map fun ow =>
            match ow with
            | none => 1
            | some win => 2 * (eFreeWindowParamsBin win).length + 3).sum =
        ((wps b (e k)).map winCost).sum := by
      rw [← List.sum_map_mul_left, ← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro ow _
      cases ow with
      | none => simp [winCost]
      | some win => simp only [winCost]; omega
    have hs : e k = (BitString.equivFin gcfg.rVal).symm
        ⟨k.val, by rw [← hTwoPow]; exact k.isLt⟩ :=
      (BitString.equivFin gcfg.rVal).eq_symm_apply.mpr (Fin.ext hk)
    rw [← hWinSplit, hs]
    have hb := hBase b
    have hh := hHalo b
    dsimp only [C]
    omega
  simp only [LocalDirectoryGather.totalTicks, List.sum_map_range gcfg.outB,
    Fin.isLt, dite_true, Fin.eta]
  refine (Nat.add_le_add_left (Finset.sum_le_sum fun b _ => Nat.add_le_add_left (row b) 8)
    22).trans_eq ?_
  simp only [cost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    BitString.card, smul_eq_mul, Fintype.sum_prod_type, ← Finset.mul_sum, J, Nat.mul_assoc]
  omega

private theorem numbersBits_length (xs : List ℕ) :
    (SegmentIssuer.numbersBits xs).length = (xs.map fun v => 8 * v.bits.length + 4).sum := by
  rw [SegmentIssuer.numbersBits, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro x _
  have hd : (SegmentIssuer.digitBits x).length = 8 * x.bits.length := by
    rw [SegmentIssuer.digitBits, Nat.mul_comm 8]
    exact List.length_flatMap_of_forall_length_eq fun _ _ => rfl
  simp only [SegmentIssuer.numberBits, List.length_append, hd, List.length_cons, List.length_nil]

private theorem tagged_length (bs : List Bool) :
    (SegmentIssuer.tagged bs).length = 2 * bs.length := by
  rw [SegmentIssuer.tagged, Nat.mul_comm 2]
  exact List.length_flatMap_of_forall_length_eq fun _ _ => rfl

/-- Every `SegmentIssuer.Segments` record uses at most `s.bits.length` arena words. -/
theorem jobArena_le_bits_length (s : Segments) :
    LocalDirectoryGather.jobArena s ≤ s.bits.length := by
  have hAdm : s.adm.length ≤ (SegmentIssuer.numbersBits s.adm).length := by
    rw [numbersBits_length]
    induction s.adm with
    | nil => simp
    | cons x l ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have hTag := tagged_length s.recv
  simp only [LocalDirectoryGather.jobArena, Segments.bits, List.length_append, hTag,
    List.length_cons, List.length_nil]
  omega

/-- Linear bound on `(localJobSegments (base, lane) claims haloWords recv).bits.length`. -/
theorem localJobSegments_bits_length_le (base : LocalJobBase) (lane : LocalJobLane)
    (claims haloWords : List ℕ) (recv : List Bool)
    (baseMax shiftLen claimsLen claimBits haloLen recvLen : ℕ)
    (hBase : (eLocalJobBase base).length ≤ baseMax)
    (hShift : lane.shift.length ≤ shiftLen)
    (hClaimsL : claims.length ≤ claimsLen)
    (hClaimsB : ∀ v ∈ claims, v.bits.length ≤ claimBits)
    (hHaloL : haloWords.length ≤ haloLen)
    (hHaloB : ∀ v ∈ haloWords, v.bits.length ≤ 1)
    (hRecvL : recv.length ≤ recvLen) :
    (localJobSegments (base, lane) claims haloWords recv).bits.length ≤
      4 * baseMax + 4 * shiftLen + claimsLen * (8 * claimBits + 4) +
        12 * haloLen + 2 * recvLen + 11 +
      (lane.windowParams.map fun ow =>
        match ow with
        | none => 2
        | some win => 4 * (eFreeWindowParamsBin win).length + 6).sum := by
  have hPre : (localJobSegments (base, lane) claims haloWords recv).pre.length =
      4 * (eLocalJobBase base).length + 2 * (eLocalJobLane lane).length + 3 := by
    have hSt : (eLocalJobStatic (base, lane)).length =
        2 * (eLocalJobBase base).length + 1 + (eLocalJobLane lane).length := by
      change (Cslib.Encoding.delimit (eLocalJobBase base) ++ eLocalJobLane lane).length = _
      rw [List.length_append, Cslib.Encoding.length_delimit]
    change (Cslib.Encoding.delimit (eLocalJobStatic (base, lane))).length = _
    rw [Cslib.Encoding.length_delimit, hSt]
    omega
  have hTag := tagged_length recv
  have hCl : (SegmentIssuer.numbersBits claims).length ≤ claimsLen * (8 * claimBits + 4) := by
    rw [numbersBits_length]
    exact (sum_map_bits_le (a := 8) (b := 4) hClaimsB).trans (Nat.mul_le_mul_right _ hClaimsL)
  have hHa : (SegmentIssuer.numbersBits haloWords).length ≤ 12 * haloLen := by
    rw [numbersBits_length]
    have := (sum_map_bits_le (a := 8) (b := 4) hHaloB).trans (Nat.mul_le_mul_right _ hHaloL)
    omega
  have hBits : (localJobSegments (base, lane) claims haloWords recv).bits.length =
      (localJobSegments (base, lane) claims haloWords recv).pre.length +
      (SegmentIssuer.numbersBits claims).length + 2 +
      (SegmentIssuer.numbersBits haloWords).length + 3 + (2 * recv.length + 1) := by
    simp only [Segments.bits, List.length_append, localJobSegments, List.length_cons,
      List.length_nil, hTag]
    omega
  have hLane := eLocalJobLane_length lane
  calc (localJobSegments (base, lane) claims haloWords recv).bits.length
      = 4 * (eLocalJobBase base).length + 2 * (eLocalJobLane lane).length + 3 +
          (SegmentIssuer.numbersBits claims).length + 2 +
          (SegmentIssuer.numbersBits haloWords).length + 3 + (2 * recv.length + 1) := by
        rw [hBits, hPre]
    _ = 4 * (eLocalJobBase base).length + 4 * lane.shift.length +
          (SegmentIssuer.numbersBits claims).length +
          (SegmentIssuer.numbersBits haloWords).length + 2 * recv.length + 11 +
          2 * (lane.windowParams.map fun ow =>
            match ow with
            | none => 1
            | some win => 2 * (eFreeWindowParamsBin win).length + 3).sum := by
        rw [hLane]; omega
    _ = 4 * (eLocalJobBase base).length + 4 * lane.shift.length +
          (SegmentIssuer.numbersBits claims).length +
          (SegmentIssuer.numbersBits haloWords).length + 2 * recv.length + 11 +
          (lane.windowParams.map fun ow =>
            match ow with
            | none => 2
            | some win => 4 * (eFreeWindowParamsBin win).length + 6).sum := by
        congr 1
        rw [← List.sum_map_mul_left]
        congr 1
        apply List.map_congr_left
        intro ow _
        cases ow with
        | none => rfl
        | some win => dsimp only; omega
    _ ≤ _ := by
        exact Nat.add_le_add (by omega) (le_refl _)

/-- Combined bound on `(segs.map jobArena).sum` and `(segs.map (·.ticks + 1)).sum + 2` from a
total bit-length bound across `segs`. -/
theorem segments_arena_and_ticks_le (segs : List Segments) (B : ℕ)
    (hBits : (segs.map fun sg => sg.bits.length).sum ≤ B) :
    (segs.map LocalDirectoryGather.jobArena).sum ≤ B ∧
    (segs.map fun sg => sg.ticks + 1).sum + 2 ≤ 5 * B + 41 * segs.length + 2 := by
  have hA : (segs.map LocalDirectoryGather.jobArena).sum ≤
      (segs.map fun sg => sg.bits.length).sum := by
    clear hBits
    induction segs with
    | nil => simp
    | cons sg t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (jobArena_le_bits_length sg) ih
  have hT : (segs.map fun sg => sg.ticks + 1).sum ≤
      5 * (segs.map fun sg => sg.bits.length).sum + 41 * segs.length := by
    clear hBits hA
    induction segs with
    | nil => simp
    | cons sg t ih =>
      have ht := Segments.ticks_le sg
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  exact ⟨hA.trans hBits, by omega⟩

/-! ### Window tables, `FitsSpec`, Cartier pins, and Region-0 static bounds -/

/-- The packed checker pays for every gate and every argument occurrence. This single
weight bounds the two sorts of window entries, including at internal nodes of the DAG. -/
private def windowWeight (D : AugDag) (i : ℕ) := D.cache.size i + D.cache.arity i

private theorem windowWeight_additive {D : AugDag} (hD : D.ChildrenEarlier) :
    (∀ node n a b, D.nodes[node]? = some (.comp n a b) →
      windowWeight D a + windowWeight D b ≤ windowWeight D node) ∧
    (∀ node n1 n2 l r, D.nodes[node]? = some (.parallel n1 n2 l r) →
      windowWeight D l + windowWeight D r ≤ windowWeight D node) := by
  refine ⟨fun node n a b h => ?_, fun node n1 n2 l r h => ?_⟩
  all_goals
    simp only [windowWeight, Circuits.Boolean.Dag.cache_size, Circuits.Boolean.Dag.cache_arity,
      D.size_of_getElem? h fun _ => hD.lt h, D.aritySum_of_getElem? h fun _ => hD.lt h,
      Circuits.Boolean.DagNode.sizeStep, Circuits.Boolean.DagNode.aritySumStep]
    omega

private theorem sortTraceTable_sum_le {D : AugDag} (hD : D.ChildrenEarlier) {f : ℕ → ℕ}
    (hf : ∀ i, f i ≤ windowWeight D i) :
    ∀ d node p, p ∈ sortTraceTable D f d node → p.1 + p.2 ≤ windowWeight D node
  | 0, _, _, hp | 1, _, _, hp => by simp [sortTraceTable] at hp
  | d + 2, node, p, hp => by
    cases hch : sortTraceChildren D node with
    | none => simp [sortTraceTable, hch] at hp
    | some lr =>
      obtain ⟨l, r⟩ := lr
      have hSum : windowWeight D l + windowWeight D r ≤ windowWeight D node := by
        obtain ⟨hComp, hPar⟩ := windowWeight_additive hD
        obtain ⟨i, j, k, hi, hj, hk, a, b, h⟩ := sortTraceChildren_path hch
        unfold compChild? at hi hj hk
        grind only
      simp only [sortTraceTable, hch, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact (Nat.add_le_add (hf l) (hf r)).trans hSum
      · exact (sortTraceTable_sum_le hD hf (d + 1) l p hp).trans
          ((Nat.le_add_right ..).trans hSum)

/-- Lengths and entry-sum bounds for `windowGateTable`, `windowArgTable`, and `mkWindowCfg`
offsets whenever the augmented graph circuit fits in `R` packed processors. -/
theorem windowTables_bounds
    (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (R : ℕ) (ht : 2 ≤ t) (hn : 24 ≤ n)
    (hfit : WriterFits r (w + 1) n t)
    (hPack : packedProcessorCount
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit)
      (w + 1) n t ≤ R) :
    let D0 := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
    let d := Nat.clog 2 (advice.length + t)
    let gTbl := windowGateTable emit addr sel cmp family alu w n t p s.pc dst advice.length
    let aTbl := windowArgTable emit addr sel cmp family alu w n t p s.pc dst advice.length
    gTbl.length = d - 1 ∧ aTbl.length = d - 1 ∧
    (∀ q ∈ gTbl, q.1 + q.2 ≤ R * n) ∧
    (∀ q ∈ aTbl, q.1 + q.2 ≤ R * n) ∧
    D0.cache.size (augmentedDagAdviceSubIdx t p - 3) + 2 ≤ R * n + 2 ∧
    D0.cache.arity (augmentedDagAdviceSubIdx t p - 3) ≤ R * n ∧
    augInputCount r (w + 1) n t s.pc ≤ R * n := by
  intro D0 d gTbl aTbl
  let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit
  have hDivPos : 0 < n / 24 := by omega
  have hCeil : (augInputCount r (w + 1) n t s.pc + C.size + augOutputCount r (w + 1) n t +
      (PairSweep.orderedConsumers C).length) ≤ R * n := by
    unfold packedProcessorCount at hPack
    have h := (ceilDiv_le_iff_le_mul hDivPos).mp ((Nat.le_add_right _ _).trans hPack)
    rw [Nat.mul_comm (n / 24) R] at h
    exact h.trans (Nat.mul_le_mul_left R (Nat.div_le_self n 24))
  have hCache := augEmptyDag_cache_eq emit addr sel cmp family alu w n t p s advice dst hfit
  change D0.cache.size D0.root = C.size ∧
    D0.cache.outputCount D0.root = augOutputCount r (w + 1) n t ∧
    D0.cache.arity D0.root + D0.cache.outputCount D0.root =
      (PairSweep.orderedConsumers C).length at hCache
  have hRoot : windowWeight D0 D0.root ≤ R * n := by
    unfold windowWeight
    omega
  have hInLe : augInputCount r (w + 1) n t s.pc ≤ R * n := by omega
  have hV := augmentedDagSlice_valid emit addr sel cmp family alu w n t p s.pc dst hfit
    advice.length 0 [] []
  dsimp only at hV
  have hd1 : 1 ≤ d := Nat.clog_pos (by decide) (ht.trans (Nat.le_add_left ..))
  obtain ⟨stSym, hStSym, hSym⟩ :=
    augmentedDagSlice_sortTraceSymm emit addr sel cmp family alu w n t p s.pc dst hfit advice.length
  have hBlocks := (augmentedDagSlice_clock_trace emit addr sel cmp family alu w n t p s.pc dst
    ht hfit advice.length 0 [] []).2 stSym hStSym
  have hBoth : windowWeight D0 (augmentedDagAdviceSubIdx t p - 3) +
      windowWeight D0 stSym ≤ R * n := by
    apply le_trans _ hRoot
    unfold windowWeight
    rw [Nat.add_add_add_comm]
    exact Nat.add_le_add hBlocks.1 hBlocks.2
  have hClock := (Nat.le_add_right ..).trans hBoth
  have hTrace := (Nat.le_add_left ..).trans hBoth
  have table (f : ℕ → ℕ) (hf : ∀ i, f i ≤ windowWeight D0 i) :
      let st := (sortTraceOfAtc D0 (augmentedDagAdviceSubIdx t p + 12 + 39 * d)).getD 0
      let rows := sortTraceTable D0 f d st
      rows.length = d - 1 ∧ ∀ q ∈ rows, q.1 + q.2 ≤ R * n := by
    dsimp only
    rw [hStSym, Option.getD_some]
    exact ⟨sortTraceTable_length d hd1 hSym,
      fun q hq => (sortTraceTable_sum_le hV.1 hf d stSym q hq).trans hTrace⟩
  obtain ⟨gLen, gBound⟩ := table D0.cache.size (fun _ => Nat.le_add_right ..)
  obtain ⟨aLen, aBound⟩ := table D0.cache.arity (fun _ => Nat.le_add_left ..)
  unfold windowWeight at hClock
  exact ⟨gLen, aLen, gBound, aBound, by omega, by omega, hInLe⟩

theorem vertBound_le_self (litBase n headLen x : ℕ) :
    vertBound litBase n headLen x ≤ x := by
  unfold vertBound
  dsimp only
  set r := x - litBase
  have hr : r ≤ x := Nat.sub_le x litBase
  have h1 : (r / n) * (n / 24) ≤ (r / n) * n := Nat.mul_le_mul_left _ (Nat.div_le_self n 24)
  have h2 : min (n / 24) ((r % n - headLen) / 12) ≤ r % n :=
    (min_le_right ..).trans ((Nat.div_le_self _ 12).trans (Nat.sub_le _ _))
  have h3 : (r / n) * n + r % n = r := by rw [Nat.mul_comm]; exact Nat.div_add_mod r n
  omega

/-- Single-envelope constructor for `ComputeWindowRanges.FitsSpec`. -/
theorem computeWindowRanges_fitsSpec_of_bounds
    {V cfg0 out0 ℓ X : ℕ} {cfg : WindowCfg} {argTbl gateTbl : List (ℕ × ℕ)}
    (hX : Fits V X)
    (h24 : 24 ≤ X) (hCfg : cfg0 + 20 ≤ X) (hOut : out0 + 8 ≤ X)
    (hBase : ℓ * cfg.twoLow + cfg.twoLow ≤ X)
    (hFirstCount : cfg.mLit + cfg.twoLow + 7 ≤ X)
    (hArgTab : cfg.argTblPtr + 2 * argTbl.length ≤ X)
    (hGateTab : cfg.gateTblPtr + 2 * gateTbl.length ≤ X)
    (hPow : 2 * 2 ^ cfg.dSub1 ≤ X)
    (hArgSums : ∀ p ∈ argTbl, p.1 + p.2 ≤ X)
    (hGateSums : ∀ p ∈ gateTbl, p.1 + p.2 ≤ X)
    (hQEnd : cfg.qBase + cfg.qSpan ≤ X) :
    ComputeWindowRanges.FitsSpec V cfg0 out0 ℓ cfg argTbl gateTbl where
  fit24 := hX.of_le h24
  fitCfg := hX.of_le hCfg
  fitOut := hX.of_le hOut
  fitBase := hX.of_le hBase
  fitFirstCount := hX.of_le hFirstCount
  fitArgTab := hX.of_le hArgTab
  fitGateTab := hX.of_le hGateTab
  fitPow := hX.of_le hPow
  fitArgSums p hp := hX.of_le (hArgSums p hp)
  fitGateSums p hp := hX.of_le (hGateSums p hp)
  fitVert := hX.of_le <| by
    have h1 := vertBound_le_self cfg.litBase cfg.nVal cfg.headLen
      (min cfg.mLit (ℓ * cfg.twoLow - cfg.pad))
    have h2 : min cfg.mLit (ℓ * cfg.twoLow - cfg.pad) ≤ cfg.mLit := min_le_left ..
    omega
  fitQEnd := hX.of_le hQEnd
  fitFirst := hX.of_le <| by
    have : min cfg.mLit (ℓ * cfg.twoLow - cfg.pad) ≤ cfg.mLit := min_le_left ..
    omega
  fitGOff := hX.of_le <| by
    have h1 := vertBound_le_self cfg.litBase cfg.nVal cfg.headLen
      (min cfg.mLit (ℓ * cfg.twoLow - cfg.pad))
    have h2 : min cfg.mLit (ℓ * cfg.twoLow - cfg.pad) ≤ cfg.mLit := min_le_left ..
    omega
  fitKOff := hX.of_le <| by
    have h1 : min cfg.mLit (ℓ * cfg.twoLow - cfg.pad) / 8 ≤ cfg.mLit :=
      (Nat.div_le_self _ 8).trans (min_le_left ..)
    omega

/-- Upper bounds on every `(entryTag, entryArg)` in `TorusEntryInput.pins`. -/
theorem torusInputPins_bounds {ι : Type*} {h c I M A : ℕ}
    (param : ι ≃ Fin h) (axes : Option ι ≃ Fin c) (src : TorusEntryInput.Layout) :
    ∀ p ∈ TorusEntryInput.pins I M A
        (TorusEntryInput.addresses param axes src),
      BitFrame.Loop.entryTag p ≤ max src.source (max src.target src.exponent) + h + 3 ∧
      BitFrame.Loop.entryArg p ≤ max I (max M A) + 1 := by
  intro p hp
  cases p with
  | literal b =>
    simp only [BitFrame.Loop.entryTag, BitFrame.Loop.entryArg]
    have := Bool.toNat_le b
    omega
  | bit a i =>
    let top := max src.source (max src.target src.exponent) + h + 2
    have below := TorusEntryInput.addresses_below param axes src top
      (by unfold top; omega) (by unfold top; omega) (by unfold top; omega)
    obtain ⟨ha, hi⟩ := TorusEntryInput.bit_mem_pins below hp
    simp only [BitFrame.Loop.entryTag, BitFrame.Loop.entryArg]
    unfold top at ha
    omega

/-- Upper bounds on every `(pinTag, pinArg)` in a packed Cartier `nativePins` list. -/
theorem nativePins_bounds {c I M A b k : ℕ} (bitBase : ℕ)
    (axis : Fin c → PublicTorusAxis) (fixed : PublicTorusEntry) :
    ∀ p ∈ ((TorusEntryAddresses.packed c I M A bitBase).layout axis b k).nativePins
        fixed torusReadOrDraw,
      GuessFrame.Loop.pinTag p ≤ 3 ∧
      GuessFrame.Loop.pinArg p ≤ bitBase + TorusEntryInput.span c I M A := by
  intro p hp
  cases p with
  | literal b' =>
    cases b' <;> simp [GuessFrame.Loop.pinTag, GuessFrame.Loop.pinArg]
  | choose =>
    simp [GuessFrame.Loop.pinTag, GuessFrame.Loop.pinArg]
  | read addr =>
    have hb := TorusEntryAddresses.packed_read_bounds bitBase addr axis fixed hp
    simp only [GuessFrame.Loop.pinTag, GuessFrame.Loop.pinArg, TorusEntryInput.span]
    omega

/-- Linear bit-length bound on `freeWindowConstPrefix`. -/
theorem freeWindowConstPrefix_length_le (w n t pc : ℕ) (origStartRow : List ℕ)
    (adviceLen R sz wc B : ℕ)
    (hn : n.bits.length ≤ B) (ht : t.bits.length ≤ B) (hpc : pc.bits.length ≤ B)
    (hAdv : adviceLen.bits.length ≤ B) (hR : R.bits.length ≤ B) (hSz : sz.bits.length ≤ B)
    (hRow : ∀ x ∈ origStartRow, x.bits.length ≤ B) :
    (freeWindowConstPrefix w n t pc origStartRow adviceLen R sz wc).length ≤
      2 * w + 2 * wc + 12 * B + 18 + origStartRow.length * (4 * B + 2) := by
  have hL : (Cslib.Encoding.encList Cslib.Encoding.encNat origStartRow).length ≤
      origStartRow.length * (2 * B + 1) := by
    rw [encList_encNat_length]
    exact sum_map_bits_le (a := 2) (b := 1) hRow
  have h2L : 2 * (origStartRow.length * (2 * B + 1)) = origStartRow.length * (4 * B + 2) := by
    ring
  have hU : ∀ m, (encUnary m).length = m := fun m => by simp [encUnary_apply]
  have hN : ∀ m, (encNat m).length = m.bits.length := fun m => rfl
  simp only [freeWindowConstPrefix, List.length_append, Cslib.Encoding.length_delimit, hU, hN]
  omega

/-- Generic upper bound on `(packStaticRegion inp).rawWords.length` from per-table bounds. -/
theorem packStaticRegion_length_le (inp : StaticRegionInput)
    {initB stageB scB fldB tblB prefB bitB guessB layB baseB seedB haloB recvB : ℕ}
    (hInit : inp.initTab.length ≤ initB)
    (hStages : inp.stages.length ≤ stageB)
    (hSc : inp.scalars.length ≤ scB)
    (hFld : inp.fieldTbl.length ≤ fldB)
    (hArg : inp.argTbl.length ≤ tblB)
    (hGate : inp.gateTbl.length ≤ tblB)
    (hPref : inp.prefBits.length ≤ prefB)
    (hBit : inp.pinsBit.length ≤ bitB)
    (hGuess : inp.pinsGuess.length ≤ guessB)
    (hBase : ∀ lam b, (eLocalJobBase (inp.baseObjs lam b)).length ≤ baseB)
    (hSeed : ∀ lam b, (inp.seeds lam b).length ≤ seedB)
    (hHalo : ∀ lam b, (inp.halos lam b).length ≤ haloB)
    (hRecv : ∀ lam b, (inp.recvs lam b).length ≤ recvB)
    (hLay : inp.numLayouts * (1 + inp.outB * (4 * baseB + 2 * seedB + 3 * haloB + 2 * recvB + 10)) ≤
      layB) :
    (packStaticRegion inp).rawWords.length ≤
      95 + initB + 2 * stageB + scB + fldB + 4 * tblB + prefB + 2 * bitB + 2 * guessB + layB := by
  rw [packStaticRegion_length, Nat.add_assoc]
  refine Nat.add_le_add (by omega) (le_trans ?_ hLay)
  rw [Nat.mul_add, Nat.mul_one]
  refine Nat.add_le_add_left ?_ _
  have sum_bound {n m : ℕ} {f : Fin n → ℕ} (h : ∀ i, f i ≤ m) :
      ∑ i, f i ≤ n * m := by
    simpa using Finset.sum_le_card_nsmul Finset.univ f m (fun i _ => h i)
  refine sum_bound fun lam => ?_
  -- Separate the seven fixed words per output from the tagged table payload.
  have splitCost (m : ℕ) : m + 10 = 7 + (m + 3) := by omega
  rw [splitCost, Nat.mul_add inp.outB, Nat.mul_comm inp.outB 7]
  refine Nat.add_le_add_left (sum_bound fun b => ?_) _
  rw [tagged_length, Cslib.Encoding.length_delimit]
  have := hBase lam b
  have := hSeed lam b
  have := hHalo lam b
  have := hRecv lam b
  omega

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
