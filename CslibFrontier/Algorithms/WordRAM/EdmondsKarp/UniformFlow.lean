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
public import CslibFrontier.Algorithms.WordRAM.Karger.Contract
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Bounds
import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Spec
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.Realization.ArrayScan
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith

/-!
# Uniform Word-RAM program for dense Edmonds–Karp maximum flow and minimum cut

Uniform `Basis.exact` flat program and `O((n + 1) ^ 5)` runtime bound for dense maximum flow and
minimum `s`–`t` cut (`exists_edmondsKarp_program`).

## Main definitions

* `Cslib.Algorithms.WordRAM.EdmondsKarp.encodeFlowInput`, `ekFlowAddr`, `ekCutAddr`,
  `ekWorkspace`: input encoding, output flow and cut addresses, and workspace frontier.

## Main results

* `Cslib.Algorithms.WordRAM.EdmondsKarp.exists_edmondsKarp_program`: uniform `O((n + 1) ^ 5)`
  Word-RAM maximum flow and minimum cut program.

## References

* [EdmondsKarp1972]
* [CLRS2009]
-/

public section

namespace Cslib.Algorithms.WordRAM.EdmondsKarp

open Cslib.Algorithms.Lean.MaxFlow Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.Algorithms.WordRAM.Karger

/-! ### Uniform dense Edmonds–Karp flat program -/

section UniformEK

/-- Word-RAM input `n :: s :: t :: flattenMatrix N.cap`: vertex count at address `1`, source at `2`,
sink at `3`, and row-major capacity matrix `N.cap u v` at `4 + u * n + v`. -/
@[expose] def encodeFlowInput {n : ℕ} (N : Network (Fin n)) : List ℕ :=
  n :: N.s.val :: N.t.val :: flattenMatrix N.cap

/-- Output address of the final flow value `f u v` left by `exists_edmondsKarp_program`. -/
@[expose] def ekFlowAddr (n u v : ℕ) : ℕ := 4 + n * n + u * n + v

/-- Output address of the final residual distance of `x` (`< n` iff `x` lies in the minimum cut)
left by `exists_edmondsKarp_program`. -/
@[expose] def ekCutAddr (n x : ℕ) : ℕ := 4 + n * n + n * n + x

/-- Memory frontier required by `exists_edmondsKarp_program`: `4 + 2 * n^2 + 2 * n`. -/
@[expose] def ekWorkspace (n : ℕ) : ℕ := 4 + 2 * (n * n) + 2 * n

attribute [local wram_arith] ekWorkspace ekScratch ekBound CtxFits

private def ekFullMain (d : ℕ × ℕ × ℕ) : Memory.Prog ℕ := do
  let n := d.1
  let s := d.2.1
  let t := d.2.2
  let _ ← Memory.alloc (ekScratch n)
  if s < n ∧ t < n then
    let m ← arrayMaxProg 4 (n * n)
    ekProg (⟨n, 4, 4 + n * n, m⟩, (s, t))
  else
    pure 0

private def ekFullProg (_ : Unit) : Memory.Prog ℕ := do
  let n ← Memory.read 1
  let s ← Memory.read 2
  let t ← Memory.read 3
  ekFullMain (n, s, t)

private theorem ekFullMain_realizes :
    Realizes .exact ekFullMain (WordEncoding.encode (α := ℕ × ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d st => st.frontier = 4 + d.1 * d.1 ∧ Fits w (ekWorkspace d.1) ∧
        ∃ B, (∀ i < d.1 * d.1, st.mem (4 + i) ≤ B) ∧ Fits w (ekBound d.1 B))
      (fun _ _ => 0) := by
  unfold ekFullMain
  realize [realizes_arrayMaxProg, ekProg_realizes]
  all_goals
    obtain ⟨hfr, hw, B, hB, hwB⟩ := h
    try assumption
    try wram_omega
  · have hal : ∀ i < d.1 * d.1,
        ((Memory.spec 0).clientState s (Memory.alloc (ekScratch d.1))).mem (4 + i) ≤ B :=
      fun i hi => (Memory.mem_step_of_lt_frontier s (.alloc (ekScratch d.1))
        (hfr.symm ▸ by omega) (by simp)).trans_le (hB i hi)
    have hM := (arrayMaxProg_spec hal).1
    refine ⟨le_rfl, by wram_omega, hwB.of_le ?_⟩
    dsimp only [ekBound]
    gcongr <;> exact hM

private theorem ekFullProg_realizes :
    Realizes .exact ekFullProg (WordEncoding.encode (α := Unit)) (WordEncoding.encode (α := ℕ))
      (fun w _ st => st.frontier = 4 + st.mem 1 * st.mem 1 ∧ Fits w (ekWorkspace (st.mem 1)) ∧
        ∃ B, (∀ i < st.mem 1 * st.mem 1, st.mem (4 + i) ≤ B) ∧ Fits w (ekBound (st.mem 1) B))
      (fun _ _ => 0) := by
  unfold ekFullProg
  realize [ekFullMain_realizes]
  all_goals
    obtain ⟨hfr, hw, B, hB, hwB⟩ := h
    first | exact hfr | exact ⟨B, hB, hwB⟩ | wram_omega

private theorem flowInit_mem_matrix {n : ℕ} (N : Network (Fin n)) {i : ℕ} (hi : i < n * n) :
    (Memory.State.init (encodeFlowInput N)).mem (4 + i) =
      (flattenMatrix N.cap)[i]'((length_flattenMatrix N.cap).symm ▸ hi) :=
  Data.init_mem_slice (r := 0) (encodeFlowInput N) [n, N.s.val, N.t.val] (flattenMatrix N.cap) []
    (by simp [encodeFlowInput]) ((length_flattenMatrix N.cap).symm ▸ hi)

private theorem flowInit_mat_eq {n : ℕ} (N : Network (Fin n)) (u v : Fin n) :
    (Memory.State.init (encodeFlowInput N)).mem (4 + u.val * n + v.val) = N.cap u v := by
  rw [Nat.add_assoc, flowInit_mem_matrix N (List.mul_add_lt_sq u.isLt v.isLt),
    getElem_flattenMatrix]

private theorem flowInit_le {n B : ℕ} {N : Network (Fin n)} (hB : ∀ u v, N.cap u v ≤ B)
    {i : ℕ} (hi : i < n * n) : (Memory.State.init (encodeFlowInput N)).mem (4 + i) ≤ B := by
  rw [flowInit_mem_matrix N hi]
  obtain ⟨u, v, huv⟩ := mem_flattenMatrix_iff.mp (List.getElem_mem _)
  exact huv ▸ hB u v

private theorem inputFits_encodeFlowInput {n B w : ℕ} (N : Network (Fin n))
    (hB : ∀ u v, N.cap u v ≤ B) (hw : Fits w (ekWorkspace n)) (hwB : Fits w (ekBound n B)) :
    InputFits w (encodeFlowInput N) := by
  have hBw : Fits w B := by wram_omega
  refine ⟨by
      simp only [encodeFlowInput, List.length_cons, length_flattenMatrix]
      wram_omega,
    fun x hx => ?_⟩
  simp only [encodeFlowInput, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | hx
  · wram_omega
  · wram_omega [N.s.isLt]
  · wram_omega [N.t.isLt]
  · obtain ⟨u, v, rfl⟩ := mem_flattenMatrix_iff.mp hx
    exact hBw.of_le (hB u v)

private theorem ekFullProg_framed {n B w : ℕ} (N : Network (Fin n)) (hst : N.s ≠ N.t)
    (hB : ∀ u v, N.cap u v ≤ B) (hw : Fits w (ekWorkspace n)) (hwB : Fits w (ekBound n B)) :
    let st := Memory.State.init (encodeFlowInput N)
    Memory.FramedTriple w st (ekFullProg ()) (25 * (n + 1) ^ 5) Set.univ fun res st' =>
      let C_cut : Finset (Fin n) := Finset.univ.filter fun x => st'.mem (ekCutAddr n x.val) < n
      ∃ f : N.Flow,
        (∀ u v : Fin n, st'.mem (ekFlowAddr n u.val v.val) = f u v) ∧
        f.IsMaxFlow ∧ N.IsMinCut C_cut ∧ C_cut = f.reachableCut ∧
        f.value = (N.cutCapacity C_cut : ℤ) ∧ res = N.cutCapacity C_cut := by
  set st := Memory.State.init (encodeFlowInput N)
  have hfr : st.frontier = 4 + n * n := by
    simp only [st, Memory.State.init, encodeFlowInput, List.length_cons, length_flattenMatrix]
    omega
  have hwf : Memory.WellFormed w st :=
    Memory.wellFormed_init (inputFits_encodeFlowInput N hB hw hwB)
      (by
        simp only [encodeFlowInput, List.length_cons, length_flattenMatrix]
        wram_omega)
  have h1 : st.mem 1 = n := by simp [st, Memory.State.init, encodeFlowInput]
  have h2 : st.mem 2 = N.s.val := by simp [st, Memory.State.init, encodeFlowInput]
  have h3 : st.mem 3 = N.t.val := by simp [st, Memory.State.init, encodeFlowInput]
  have hmain : Memory.FramedTriple w st (ekFullMain (n, N.s.val, N.t.val))
      ((n * n + ekCost n) + (ekScratch n + 1)) Set.univ fun res st' =>
      let C_cut : Finset (Fin n) := Finset.univ.filter fun x => st'.mem (ekCutAddr n x.val) < n
      ∃ f : N.Flow,
        (∀ u v : Fin n, st'.mem (ekFlowAddr n u.val v.val) = f u v) ∧
        f.IsMaxFlow ∧ N.IsMinCut C_cut ∧ C_cut = f.reachableCut ∧
        f.value = (N.cutCapacity C_cut : ℤ) ∧ res = N.cutCapacity C_cut := by
    rw [ekFullMain]
    dsimp only
    refine Memory.FramedTriple.alloc_bind (by wram_omega) ?_
    set st1 : Memory.State := ⟨clear st.mem st.frontier (ekScratch n), st.frontier + ekScratch n⟩
    have hwf1 : Memory.WellFormed w st1 :=
      hwf.step (o := .alloc (ekScratch n)) (show Fits w (st.frontier + ekScratch n) by wram_omega)
    have hlo1 : ∀ a < 4 + n * n, st1.mem a = st.mem a := fun a ha =>
      clear_of_not_owns fun h => by
        have : st.frontier ≤ a := h.1
        omega
    have hmat1 : ∀ u v : Fin n, st1.mem (4 + u.val * n + v.val) = N.cap u v := fun u v =>
      (hlo1 _ (by
        have := List.mul_add_lt_sq u.isLt v.isLt
        omega)).trans (flowInit_mat_eq N u v)
    have hal : ∀ i < n * n, st1.mem (4 + i) ≤ B := fun i hi =>
      (hlo1 _ (by omega)).trans_le (flowInit_le hB hi)
    rw [ite_eq_left ⟨N.s.isLt, N.t.isLt⟩]
    have harr := arrayMaxProg_framed (w := w) (base := 4) (len := n * n) (s := st1) (by wram_omega)
    obtain ⟨M, t1, hM_res, -, hmax_eq, -, -, ht1⟩ := harr.exists_eq
    subst ht1
    have hM_spec : M ≤ B ∧ ∀ i < n * n, st1.mem (4 + i) ≤ M := hM_res ▸ arrayMaxProg_spec hal
    have hM_ge : ∀ u v : Fin n, N.cap u v ≤ M := fun u v => by
      have h := hM_spec.2 (u.val * n + v.val) (List.mul_add_lt_sq u.isLt v.isLt)
      rwa [← Nat.add_assoc, hmat1 u v] at h
    refine hmax_eq.call_eq (Set.empty_subset _) ?_
    refine ((ekProg_framedTriple N hst hM_ge
        ⟨le_rfl, by wram_omega, hwB.of_le (by
          dsimp only [ekBound]
          gcongr <;> exact hM_spec.1)⟩
        hwf1 (by wram_omega) hmat1).frame_mono (Set.subset_univ _)).mono le_rfl ?_
    rintro res st' ⟨f, hflow, _, hmax, hmin, hC_eq, hval, hres⟩
    exact ⟨f, fun u v => hflow u v, hmax, hmin, hC_eq, hval, hres⟩
  obtain ⟨_, _, -, -, hmain_eq, -, hpost⟩ := hmain.exists_eq
  have hcost : ((n * n + ekCost n) + (ekScratch n + 1)) + 3 ≤ 25 * (n + 1) ^ 5 := by
    have hpow : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
    have h1pow : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    dsimp only [ekScratch, ekCost]
    nlinarith
  rw [ekFullProg]
  framed_triple [h1, h2, h3]

/-- **Dense Edmonds–Karp on the Word-RAM** ([EdmondsKarp1972], Theorem 1; [CLRS2009],
Theorem 26.8): one uniform flat program over `Basis.exact` that, on `encodeFlowInput N` for any
network `N : Network (Fin n)` with `N.s ≠ N.t` and capacities at most `B`, halts within
`C * (n + 1) ^ 5` instructions at every word width fitting `ekWorkspace n` and `ekBound n B`.
This formalizes the dense `O((n + 1) ^ 5)` adjacency-matrix variant rather than the sparse
`O(|V| |E| ^ 2)` adjacency-list bound of [CLRS2009], Theorem 26.8. It returns the maximum flow
value `N.cutCapacity C_cut`, stores a maximum flow `f` at `ekFlowAddr`, and marks the minimum cut
`C_cut = f.reachableCut` at `ekCutAddr < n`. -/
theorem exists_edmondsKarp_program :
    ∃ (R C pc : ℕ), 0 < C ∧ ∃ prog : Program .exact R,
      ∀ {n : ℕ} (N : Network (Fin n)) (B w : ℕ), N.s ≠ N.t →
        (∀ u v, N.cap u v ≤ B) → Fits w (ekWorkspace n) → Fits w (ekBound n B) →
        ∃ (y : Data R) (steps res : ℕ) (f : N.Flow),
          let C_cut : Finset (Fin n) := Finset.univ.filter fun x => y.mem (ekCutAddr n x.val) < n
          Runs w prog (State.init (encodeFlowInput N)) ⟨pc, y⟩ steps ∧
          step w prog ⟨pc, y⟩ = .halt res ∧
          steps + 1 ≤ C * (n + 1) ^ 5 ∧
          (∀ u v : Fin n, y.mem (ekFlowAddr n u.val v.val) = f u v) ∧
          f.IsMaxFlow ∧ N.IsMinCut C_cut ∧ C_cut = f.reachableCut ∧
          f.value = (N.cutCapacity C_cut : ℤ) ∧ res = N.cutCapacity C_cut := by
  obtain ⟨R, C₀, pc, prog, _, _, hprog⟩ :=
    ekFullProg_realizes.exists_standard_init_program_state_from_words 0
  refine ⟨R, 26 * C₀ + 1, pc, by omega, prog, ?_⟩
  intro n N B w hst hB hw hwB
  set st := Memory.State.init (encodeFlowInput N)
  have hfr : st.frontier = 4 + n * n := by
    simp only [st, Memory.State.init, encodeFlowInput, List.length_cons, length_flattenMatrix]
    omega
  have h1 : st.mem 1 = n := by simp [st, Memory.State.init, encodeFlowInput]
  have hlen : Fits w ((encodeFlowInput N).length + 1) := by
    simp only [encodeFlowInput, List.length_cons, length_flattenMatrix]
    wram_omega
  obtain ⟨hvh, hmc, -, f, hflow, hmax, hmin, hC_eq, hval, hres⟩ :=
    framedTriple_iff_realization.mp (ekFullProg_framed N hst hB hw hwB)
  obtain ⟨y, steps, hruns, hhalt, hmem, _, hbound⟩ :=
    hprog w () (encodeFlowInput N) (fun j => Fin.elim0 j) (Nat.zero_le _) hlen
      (inputFits_encodeFlowInput N hB hw hwB)
      ⟨h1.symm ▸ hfr, h1.symm ▸ hw, B,
        h1.symm ▸ fun i hi => flowInit_le hB hi, h1.symm ▸ hwB⟩ hvh
  rw [clientState_width w (ekFullProg ())] at hmem
  rw [clientResult_width w (ekFullProg ())] at hhalt
  have hymem : y.mem = ((Memory.spec 0).clientState st (ekFullProg ())).mem :=
    congrArg Memory.State.mem hmem
  exact ⟨y, steps, (Memory.spec 0).clientResult st (ekFullProg ()), f, hruns, hhalt,
    Internal.step_bound_of_cost_le (Nat.one_le_pow _ _ (Nat.succ_pos n))
      (by simpa only [Nat.add_zero] using hbound) hmc (by omega),
    fun u v => hymem.symm ▸ hflow u v, hmax, hymem.symm ▸ hmin, hymem.symm ▸ hC_eq,
    hymem.symm ▸ hval, hymem.symm ▸ hres⟩

end UniformEK

end Cslib.Algorithms.WordRAM.EdmondsKarp
