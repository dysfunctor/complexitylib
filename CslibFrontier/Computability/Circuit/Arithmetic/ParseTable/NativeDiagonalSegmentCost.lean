/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalWindowCost
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalWindowCost
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalWindowBounds
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagonalGrowthBounds

/-! # Arena and segment issuer bounds for the diagonal verifier -/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.MultiTapeTM Universal
open Cslib.WordRAM.RegisterTrace.Compiler
open Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.Jobs.SegmentIssuer
open Cslib.WordRAM.Probe.NativeTraceCheck
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open CompressorClaims

private theorem window_le_lane (lane : LocalJobLane) (win : FreeWindowParams)
    (hw : some win ∈ lane.windowParams) :
    (eFreeWindowParamsBin win).length ≤ (eLocalJobLane lane).length := by
  let f : Option FreeWindowParams → ℕ := fun ow =>
    match ow with
    | none => 1
    | some x => 2 * (eFreeWindowParamsBin x).length + 3
  have h : 2 * (eFreeWindowParamsBin win).length + 3 ≤ (lane.windowParams.map f).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨some win, hw, rfl⟩)
  rw [eLocalJobLane_length]
  exact (Nat.le_trans (by omega : (eFreeWindowParamsBin win).length ≤
    2 * (eFreeWindowParamsBin win).length + 3) h).trans (Nat.le_add_left ..)

private theorem lane_le_job (base : LocalJobBase) (lane : LocalJobLane)
    (claims halo : List ℕ) (recv : List Bool) :
    (eLocalJobLane lane).length ≤ (eLocalJob (mkLocalJob base lane claims halo recv)).length := by
  simp only [mkLocalJob, eLocalJob, eLocalJobStatic, length_encProd]
  omega

/-- Fixed cost of a segment excluding its received tape and its requests for windows. -/
def diagonalSegmentOverhead (baseMax wc card digits haloMax : ℕ) : ℕ :=
  4 * baseMax + 4 * (wc + 1) + card * (8 * digits + 4) + 12 * haloMax + 11

/-- Space for the segment arena, including all directory payloads and windows. -/
def diagonalArenaBudget (J E qDir Rc overhead windows : ℕ) : ℕ :=
  J * overhead + 2 * (2 * E * qDir + 2 * Rc) + windows

/-- Total issue clock at a given number of jobs. -/
def diagonalIssueBudget (J arena : ℕ) : ℕ := 5 * arena + 41 * J + 2

private theorem sum_segments {outB deg r qDir Rc n overhead windows : ℕ}
    (L : Level outB deg r) (dir : DirectoryTape.Rec outB deg r qDir Rc)
    (hPub : DirectoryTape.PubOK dir)
    (wps : NumberedPosition outB r → List (Option FreeWindowParams))
    (hwin : (∑ x, ((wps x).map diagonalWindowBits).sum) ≤ windows)
    (sg : Fin (outB * 2 ^ r) → Segments)
    (hs : ∀ i, let x := (positionNumber outB r).symm i
      (sg i).bits.length ≤ n.sqrt ∧ (sg i).bits.length ≤ overhead +
        2 * (DirectoryTape.recvList L x dir).length + ((wps x).map diagonalWindowBits).sum) :
    let J := outB * 2 ^ r
    let arena := diagonalArenaBudget J (outB * deg * 2 ^ r) qDir Rc overhead windows
    let segs := List.ofFn sg
    (segs.map LocalDirectoryGather.jobArena).sum ≤ arena ∧
      (segs.map fun s => s.ticks + 1).sum + 2 ≤ diagonalIssueBudget J arena ∧
      ∀ s ∈ segs, s.bits.length ≤ n.sqrt := by
  intro J arena segs
  have hb : (segs.map fun s => s.bits.length).sum ≤ arena := by
    dsimp only [segs]
    rw [List.map_ofFn, List.sum_ofFn]
    refine (Finset.sum_le_sum (fun i _ => (hs i).2)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      (positionNumber outB r).symm.sum_comp (fun x => (DirectoryTape.recvList L x dir).length),
      (positionNumber outB r).symm.sum_comp (fun x => ((wps x).map diagonalWindowBits).sum)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (sum_recvList_length_le L dir hPub)) _) hwin
  obtain ⟨ha, ht⟩ := segments_arena_and_ticks_le segs arena hb
  have hlen : segs.length = J := List.length_ofFn
  rw [hlen] at ht
  refine ⟨ha, ht, ?_⟩
  intro s hs'
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs'
  exact (hs i).1

section Orbit

variable {K D : Type} [Field K] [ScalarIndex K] [Fintype D] [DecidableEq D]
  {T : BlockTables K D} [IndexedTables T] (v : T.Valid) (e : D ≃ Fin (Fintype.card D))
  {r depth : ℕ} {hhigh : 2 ≤ T.inputLanes r depth}
  {N : (paddedButterflyLevel (h := T.inputLanes r depth) hhigh T.degree).Network K}
  {I : Type} {F : I → Level (T.outputBases depth (T.inputLanes r depth)) T.degree r}
  {M : (i : I) → (F i).Network K}
  {paths : (i : I) → VertexIteration T r depth (paddedButterflyLevel hhigh T.degree) (F i)}
  {dec : SelectionDecoder (T.IterationTape r depth (T.inputLanes r depth)) I}

variable
  (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
  (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ)
  (origStartRow : List ℕ) (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
  (dst : Fin 23) (R sz : ℕ)
  (ν : Param (n * 2) sz n →₀ ℕ)
  (checker innerProcessor : Desc) (Wd root m padded qDir low clock kBus wc m_lit hdrBound : ℕ)
  (startRow : PublicWiring.Row 115 kBus)
  (hW : ∀ a, N.width a ≤ Wd)
  (hh : T.inputLanes r depth ≤ wc + 1) (hlow : low ≤ wc + 1) (hk : kBus ≤ wc + 5)
  (hclk : clock.size ≤ wc + 1) (hadv : m_lit.size ≤ wc + 1)
  (hc : (Cslib.Encoding.delimit (eDesc checker)).length ≤ hdrBound)
  (hp : (Cslib.Encoding.delimit (eDesc innerProcessor)).length ≤ hdrBound)
  (hwin : ∀ ℓ, DiagonalWindowRoom rV wc low
    (freeWindowForLane emit addr sel cmp family alu w n t p pc origStartRow adviceV dst checker
      R wc sz (T.inputLanes r depth) low clock m_lit ν ℓ))
  {digits Rc c_loc d_loc : ℕ}
  (hb : DiagonalJobBudget T depth Wd rV wc low root m padded qDir digits hdrBound c_loc d_loc n)
  (lam : List (List Bool))
  (c : BitString (guessBitCharge T r depth (T.inputLanes r depth) Wd))
  (L : Level (T.outputBases depth (T.inputLanes r depth)) T.degree r)
  (dir : DirectoryTape.Rec (T.outputBases depth (T.inputLanes r depth)) T.degree r qDir Rc)

include hW hh hlow hk hclk hadv hc hp hwin hb

/-- A single segment fits both scratch buffers and the local issue limit. The second bound
keeps the received tape and window charges explicit for summation over the directory. -/
theorem diagonal_single_segment
    (x : NumberedPosition (T.outputBases depth (T.inputLanes r depth)) r)
    (claim : Claim (ScalarIndex.size K) digits) :
    let lane := orbitLocalJobLane v fixed emit addr sel cmp family alu w n t p pc origStartRow
      adviceV dst checker R wc sz low clock m_lit ν lam x
    let recv := DirectoryTape.recvList L x dir
    let sg := orbitLocalJobSegments v e fixed emit addr sel cmp family alu w n t p pc origStartRow
      adviceV dst checker innerProcessor Wd root m padded qDir R wc sz low clock kBus m_lit
      startRow ν lam c x recv claim
    let baseMax := diagonalBaseLength T depth Wd root m padded qDir wc hdrBound
    let overhead := diagonalSegmentOverhead baseMax wc (ScalarIndex.size K) digits
      (unionLengthBound T depth Wd)
    (∀ win, some win ∈ lane.windowParams → (eFreeWindowParamsBin win).length ≤ n) ∧
      (eLocalJobLane lane).length ≤ n ∧ sg.bits.length ≤ n.sqrt ∧
      sg.bits.length ≤ overhead + 2 * recv.length +
        (lane.windowParams.map diagonalWindowBits).sum := by
  intro lane recv sg baseMax overhead
  have hjob := (diagonal_job_room v e fixed emit addr sel cmp family alu w n t p pc origStartRow
    adviceV dst R sz ν checker innerProcessor Wd root m padded qDir low clock kBus wc m_lit
    hdrBound startRow hW hh hlow hk hclk hadv hc hp hwin hb lam c L dir x claim).1
  have hlane : (eLocalJobLane lane).length ≤ n :=
    (lane_le_job _ _ _ _ _).trans (hjob.trans (Nat.sqrt_le_self n))
  refine ⟨fun win hw => (window_le_lane lane win hw).trans hlane, hlane, ?_, ?_⟩
  · unfold sg
    rw [orbitLocalJobSegments_bits]
    exact hjob
  have hbase := (diagonal_base_bounds v e fixed checker innerProcessor Wd root m padded qDir
    low clock kBus wc m_lit hdrBound startRow hW hh hlow hk hclk hadv hc hp lam x.1).1
  have hshift : lane.shift.length ≤ wc + 1 := List.length_ofFn.le.trans hh
  unfold overhead diagonalSegmentOverhead
  rw [add_right_comm _ 11]
  refine localJobSegments_bits_length_le _ lane (CompressorClaimRow.words claim)
    (orbitHaloWords v e hhigh c x) recv baseMax (wc + 1) (ScalarIndex.size K) digits
    (unionLengthBound T depth Wd) recv.length hbase hshift
    (CompressorClaimRow.words_length claim).le ?_ ?_ ?_ le_rfl
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    rw [Nat.size_eq_bits_len, CompressorClaimRow.words_get]
    exact Nat.size_le.mpr (Fin.isLt _)
  · simp only [orbitHaloWords, List.length_map, List.length_ofFn]
    exact unionLength_le v e _ _
  · intro z hz
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
    cases b <;> decide

/-- Scratch buffers, arena, issue clock and per-job limit for one admitted directory. -/
theorem diagonal_segment_bounds
    (hPub : DirectoryTape.PubOK dir)
    (claims : Fin (T.outputBases depth (T.inputLanes r depth) * 2 ^ r) →
      Claim (ScalarIndex.size K) digits) (windows : ℕ) :
    let h := T.inputLanes r depth
    let outB := T.outputBases depth h
    let J := outB * 2 ^ r
    let wps (x : NumberedPosition outB r) :=
      (orbitLocalJobLane v fixed emit addr sel cmp family alu w n t p pc origStartRow adviceV dst
        checker R wc sz low clock m_lit ν lam x).windowParams
    let segs := List.ofFn fun i : Fin J =>
      let x := (positionNumber outB r).symm i
      orbitLocalJobSegments v e fixed emit addr sel cmp family alu w n t p pc origStartRow adviceV
        dst checker innerProcessor Wd root m padded qDir R wc sz low clock kBus m_lit startRow ν
        lam c x (DirectoryTape.recvList L x dir) (claims i)
    let baseMax := diagonalBaseLength T depth Wd root m padded qDir wc hdrBound
    let overhead := diagonalSegmentOverhead baseMax wc (ScalarIndex.size K) digits
      (unionLengthBound T depth Wd)
    let arena := diagonalArenaBudget J (outB * T.degree * 2 ^ r) qDir Rc overhead windows
    (∑ x, ((wps x).map diagonalWindowBits).sum) ≤ windows →
    (∀ b s win, some win ∈ wps (b, s) → (eFreeWindowParamsBin win).length ≤ n) ∧
      (∀ b s, (eLocalJobLane ⟨List.replicate (h - r) false ++ List.ofFn s,
        wps (b, s)⟩).length ≤ n) ∧
      (segs.map LocalDirectoryGather.jobArena).sum ≤ arena ∧
      (segs.map fun sg => sg.ticks + 1).sum + 2 ≤ diagonalIssueBudget J arena ∧
      ∀ sg ∈ segs, sg.bits.length ≤ n.sqrt := by
  intro h outB J wps segs baseMax overhead arena hw
  have hs := diagonal_single_segment v e fixed emit addr sel cmp family alu w n t p pc origStartRow
    adviceV dst R sz ν checker innerProcessor Wd root m padded qDir low clock kBus wc m_lit
    hdrBound startRow hW hh hlow hk hclk hadv hc hp hwin hb lam c L dir
  refine ⟨fun b s => (hs (b, s) (claims (positionNumber outB r (b, s)))).1, ?_, ?_⟩
  · intro b s
    rw [show List.replicate (h - r) false ++ List.ofFn s =
      List.ofFn (T.iterationLaneEmbed r depth s) from
      ((isPrefixZeroEmbed_iterationLaneEmbed T r depth).2 s).symm]
    exact (hs (b, s) (claims (positionNumber outB r (b, s)))).2.1
  · exact sum_segments (n := n) (overhead := overhead) L dir hPub wps hw _
      fun i => (hs _ (claims i)).2.2

end Orbit

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
