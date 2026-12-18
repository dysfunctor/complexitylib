/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.DisjointSet.WordRAM.Spec
import Mathlib.Tactic.FinCases

/-!
# Native Word-RAM inverse-Ackermann amortized bounds for Union–Find

This module is Milestone 1 / an unregistered Word-RAM step toward `#5441`
(not yet a registered cited endpoint of [Tarjan1975] or [CLRS2009] §21.4 Theorem 21.14): it
transfers the abstract step-count bounds of `Cslib.DataStructure.DisjointSet.UnionFind` and
`Cslib.DataStructure.DisjointSet.Tarjan` directly to executed machine instructions of the fixed
17-register Word-RAM disjoint-set program `subroutineCode` (over `Basis.exact`, lifted to
`Basis.standard` via `StateTransitionImpl.toStandard`) using `implOfAmortized`.

## Resource bounds, cost model, and scope differences

Every operation runs on the same fixed `m`-independent machine program (`subroutineCode` /
`dynamicProgram n`) in `2 * n + 1` words `[b, b + 2 * n + 1)` whenever `Fits w (b + 2 * n + 1)`:

* **Charged `O(n)` initialization:** `initFresh` runs in at most `5 * n + 11` instructions on
  zeroed `[b, b + 2 * n + 1)`, and `initClear` runs in at most `13 * n + 21` instructions on
  arbitrary dirty `w`-bounded memory.
* **Worst-case `O(log n)` per operation (`worstCase_bound`):** every standalone `dynamicProgram n`
  call executes at most `30 * Nat.log 2 n + 68` instructions (including 1-instruction canonical
  result recoding and final `halt`).
* **Single-parameter `O(α(n))` amortized (`tarjan_amortized`):** scaled potential
  `15 * tarjanPotential n` starts at `0` after initialization and gives at most `75 * α(n) + 53`
  amortized instructions per `dynamicProgram n` call (`30 * α(n) + 52` for `same`, `75 * α(n) + 53`
  for `union`, `6` for `numComponents`).
* **Two-parameter `O(m α(m, n))` amortized (`tarjan_client_two_param`,
  `tarjan_initFresh_client_two_param`, `tarjan_initClear_client_two_param`,
  `tarjan_run_ops_fresh`, `tarjan_run_ops_reusable`):** for every adaptive client or flat-program
  operation sequence of length `m` starting from initialization, total operation instructions are
  at most `m * (75 * Nat.inverseAckermannTwo m n + 53)` (`+ 52` in flat `RunsOps`), plus the
  explicitly charged `5 * n + 11` (fresh) or `13 * n + 21` (dirty-memory) initialization cost.
* **Dense linear `O(m)` corollary (`tarjan_client_linear_of_dense`):** whenever
  `n * Nat.log 2 n ≤ m`, total operation instructions are at most `128 * m`.

Scope differences relative to [CLRS2009] §21.4 Theorem 21.14 and [Tarjan1975] (whose journal PDF
is recorded as not directly inspected in `manual/sources.md`):
1. Upfront batch initialization of all `n` singletons (`initFresh` / `initClear`) rather than
   interleaved dynamic `MAKE-SET` operations.
2. Representation-independent `DisjointSet.spec n` interface (`same`, `union`, `numComponents`)
   rather than raw `FIND-SET` root handles.
3. Operation count `m = history.length` counts post-initialization operations; initialization is
   charged separately (`≤ 5 * n + 11` fresh or `≤ 13 * n + 21` dirty-memory).
4. `Nat.inverseAckermannTwo m n` uses shift `d = m / n + 1` in the [CLRS2009] recurrence rather
   than [Tarjan1975]'s `4 * ⌈m / n⌉` threshold convention, matching the `O(m α(m, n))` bound up to
   constant shifts/factors while charging every executed machine instruction.

## Main definitions

* `Cslib.DataStructure.DisjointSet.WordRAM.impl`, `implAt`, `implWorstCase`:
  `WordRAM.StateTransitionImpl` certificates over the same fixed `subroutineCode`.
* `Cslib.DataStructure.DisjointSet.WordRAM.dynamicProgram`, `certificate`: fixed `Basis.standard`
  `DynamicProgram` and standalone `DynamicCertificate`.

## Main results

* `worstCase_bound`: `30 * Nat.log 2 n + 68` worst-case per-operation Word-RAM instruction bound.
* `tarjan_amortized`, `tarjan_amortizedAt`: single-parameter and rank-shifted `Amortized`
  instruction certificates on `certificate`.
* `tarjan_client_two_param`, `tarjan_initFresh_client_two_param`,
  `tarjan_initClear_client_two_param`: Word-RAM adaptive-client `O(m α(m, n))` step bounds toward
  `#5441`, with charged `O(n)` fresh and dirty-memory initialization.
* `tarjan_client_linear_of_dense`: `128 * m` linear instruction bound when `n * Nat.log 2 n ≤ m`.
* `tarjan_run_ops_fresh`, `tarjan_run_ops_reusable`: flat-program `RunsOps` two-parameter step
  bounds over `Basis.exact` with charged `initFreshProg` / `initClearProg`.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms* (3rd
  ed.), MIT Press, 2009, Chapters 17 and 21][CLRS2009].
* [R. E. Tarjan, *Efficiency of a Good But Not Linear Set Union Algorithm*, JACM 22(2),
  pp. 215–225, 1975][Tarjan1975].
-/

public section

namespace Cslib.DataStructure.DisjointSet.WordRAM

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.DisjointSet Reg

/-! ## `WordRAM.StateTransitionImpl` certificates over `Basis.exact` and `Basis.standard` -/

/-- Single-parameter Tarjan amortized step inequality for `UnionFind.step` over `UnionFind.Rep`. -/
theorem tarjan_step_ineq (n : ℕ) (p : Partition n) (s : UnionFind.State n) (o : Op n)
    (hr : UnionFind.Rep p s) :
    (UnionFind.step s o).trace +
        UnionFind.tarjanPotential n (Partition.discrete n) (UnionFind.step s o).state ≤
      UnionFind.tarjanCharge n p o + UnionFind.tarjanPotential n (Partition.discrete n) s := by
  obtain ⟨p', _, _, h⟩ := (UnionFind.tarjanAmortized n).step
    (by rw [UnionFind.impl_rep]; exact hr) trivial (rfl : UnionFind.Exec n s o _ _ _)
  rw [UnionFind.tarjanPotential_indep n p' (Partition.discrete n),
    UnionFind.tarjanPotential_indep n p (Partition.discrete n)] at h
  exact h

/-- Rank-shifted Tarjan amortized step inequality for `UnionFind.step` over `UnionFind.Rep`. -/
theorem tarjanAt_step_ineq (d n : ℕ) (p : Partition n) (s : UnionFind.State n) (o : Op n)
    (hr : UnionFind.Rep p s) :
    (UnionFind.step s o).trace +
        UnionFind.tarjanPotentialAt d n (Partition.discrete n) (UnionFind.step s o).state ≤
      UnionFind.tarjanChargeAt d n p o +
        UnionFind.tarjanPotentialAt d n (Partition.discrete n) s := by
  obtain ⟨p', _, _, h⟩ := (UnionFind.tarjanAmortizedAt d n).step
    (by rw [UnionFind.impl_rep]; exact hr) trivial (rfl : UnionFind.Exec n s o _ _ _)
  rw [UnionFind.tarjanPotentialAt_indep d n p' (Partition.discrete n),
    UnionFind.tarjanPotentialAt_indep d n p (Partition.discrete n)] at h
  exact h

private theorem worstCase_step_ineq (n : ℕ) (p : Partition n) (s : UnionFind.State n) (o : Op n)
    (hr : UnionFind.Rep p s) :
    (UnionFind.step s o).trace + 0 ≤ UnionFind.charge n p o + 0 :=
  Nat.add_le_add_right
    (UnionFind.stepBound n (by rw [UnionFind.impl_rep]; exact hr) trivial
      (rfl : UnionFind.Exec n s o _ _ _)) 0

/-- Single-parameter Tarjan `O(α(n))` `WordRAM.StateTransitionImpl` over `Basis.exact`
(`initPotential = 0`, `initTime = 5 * n + 11`, space `2 * n + 1`). -/
@[expose] noncomputable def impl {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl subroutineCode (spec n) w b ![n]
      (Partition.discrete n) :=
  implOfAmortized hfit
    (fun s => UnionFind.tarjanPotential n (Partition.discrete n) s)
    0
    (UnionFind.tarjanCharge n)
    (by simp only [UnionFind.tarjanPotential_init, Nat.mul_zero, le_refl])
    (by exact tarjan_step_ineq n)

/-- Rank-shifted Tarjan `O(α_d(n))` `WordRAM.StateTransitionImpl` over `Basis.exact`
(`initPotential = 15 * (n * (α_d(n) * max 1 d))`). -/
@[expose] noncomputable def implAt (d : ℕ) {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl subroutineCode (spec n) w b ![n]
      (Partition.discrete n) :=
  implOfAmortized hfit
    (fun s => UnionFind.tarjanPotentialAt d n (Partition.discrete n) s)
    (15 * (n * (Nat.inverseAckermannAt d n * max 1 d)))
    (UnionFind.tarjanChargeAt d n)
    (by simp only [UnionFind.tarjanPotentialAt_init, le_refl])
    (by exact tarjanAt_step_ineq d n)

/-- Zero-potential worst-case `O(log n)` `WordRAM.StateTransitionImpl` over `Basis.exact`. -/
@[expose] noncomputable def implWorstCase {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl subroutineCode (spec n) w b ![n]
      (Partition.discrete n) :=
  implOfAmortized hfit (fun _ => 0) 0 (UnionFind.charge n)
    (by simp only [Nat.mul_zero, le_refl])
    (by exact worstCase_step_ineq n)

private noncomputable abbrev implStandard {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl subroutineCode.toStandard (spec n) w b ![n]
      (Partition.discrete n) :=
  (impl hfit).toStandard

private noncomputable abbrev implAtStandard (d : ℕ) {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl subroutineCode.toStandard (spec n) w b ![n]
      (Partition.discrete n) :=
  (implAt d hfit).toStandard

private noncomputable abbrev implWorstCaseStandard {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl subroutineCode.toStandard (spec n) w b ![n]
      (Partition.discrete n) :=
  (implWorstCase hfit).toStandard

/-! ## Standalone `Basis.standard` `DynamicProgram` and `DynamicCertificate` -/

private def recodingOf {w b n : ℕ} {pot : Data 17 → ℕ} :
    NativeResultRecoding (spec n).Result .standard 17 w decodeOp (Rep b n w) pot :=
  NativeResultRecoding.ofCanonical rAns (fun _ => rAns) resultType resultType_eq
    fun {s x} o a _ hd => by
      cases o with
      | same _ _ => exact hd
      | union _ _ => exact hd
      | numComponents => exact hd

/-- Fixed standalone `DynamicProgram` over `Basis.standard` serving `DisjointSet.spec n`.
Independent of word width `w`, base address `b`, operation count `m`, and potential choice. -/
@[expose] def dynamicProgram (n : ℕ) : DynamicProgram (spec n) 17 .standard where
  code := .seq subroutineCode.toStandard.code (.op (.copy rAns rAns))
  output := rAns
  input := subroutineCode.input
  encode := encodeOp
  resultBank := fun _ => rAns
  resultType := resultType
  resultType_eq := resultType_eq

/-- Standalone `DynamicCertificate` over `Basis.standard` for `dynamicProgram n`. -/
noncomputable def certificate {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    DynamicCertificate (D := spec n) (dynamicProgram n) w :=
  (implStandard hfit).toCertificate (recodingOf (b := b) (n := n)) (fun _ _ _ _ => trivial)

/-! ## Worst-case `O(log n)` and Tarjan `O(α(n))` / `O(α_d(n))` certificates -/

private theorem scaledCharge_worstCase_le (n : ℕ) (p : Partition n) (o : Op n) :
    scaledCharge (UnionFind.charge n) p o ≤ 30 * Nat.log 2 n + 66 := by
  cases o <;> simp only [scaledCharge, UnionFind.charge] <;> omega

/-- Uniform single-parameter Tarjan Word-RAM body charge bound (`≤ 75 * α(n) + 51`). -/
theorem scaledCharge_tarjan_le (n : ℕ) (p : Partition n) (o : Op n) :
    scaledCharge (UnionFind.tarjanCharge n) p o ≤ 75 * Nat.inverseAckermann n + 51 := by
  have h1 := Nat.one_le_inverseAckermann n
  cases o <;> simp only [scaledCharge, UnionFind.tarjanCharge] <;> omega

/-- Uniform rank-shifted Tarjan Word-RAM body charge bound (`≤ 45 * α_d(n) + 51`). -/
theorem scaledCharge_tarjanAt_le (d n : ℕ) (p : Partition n) (o : Op n) :
    scaledCharge (UnionFind.tarjanChargeAt d n) p o ≤ 45 * Nat.inverseAckermannAt d n + 51 := by
  have h1 := Nat.one_le_inverseAckermannAt d n
  cases o <;> simp only [scaledCharge, UnionFind.tarjanChargeAt] <;> omega

/-- Worst-case per-operation Word-RAM instruction bound `30 * Nat.log 2 n + 68` on `certificate`
(including 1-instruction canonical recoding and trailing `halt`). -/
theorem worstCase_bound {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    DataStructure.Bound (certificate hfit).impl
      DynamicProgram.OperationTrace.instructions
      (fun _ _ => 30 * Nat.log 2 n + 68) := by
  intro p x o a y tr hr hv he
  have hstep := (implWorstCaseStandard hfit).toBound (recodingOf (b := b) (n := n))
    (fun _ _ _ _ => trivial) (fun _ => rfl) hr hv he
  have hle := scaledCharge_worstCase_le n p o
  change tr.instructions ≤ scaledCharge (UnionFind.charge n) p o + 1 + 1 at hstep
  dsimp only
  omega

/-- Single-parameter `O(α(n))` amortized Word-RAM instruction certificate on `certificate`
(unregistered Word-RAM step toward `#5441`). -/
theorem tarjan_amortized {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    DataStructure.Amortized (certificate hfit).impl
      DynamicProgram.OperationTrace.instructions
      (fun _ x => 15 * UnionFind.tarjanPotential n (Partition.discrete n) (stateOfMem b n x.mem))
      (fun p o => scaledCharge (UnionFind.tarjanCharge n) p o + 2) :=
  (implStandard hfit).toAmortized (recodingOf (b := b) (n := n)) (fun _ _ _ _ => trivial)

/-- Rank-shifted `O(α_d(n))` amortized Word-RAM instruction certificate on `certificate`
(unregistered Word-RAM step toward `#5441`). -/
theorem tarjan_amortizedAt (d : ℕ) {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    DataStructure.Amortized (certificate hfit).impl
      DynamicProgram.OperationTrace.instructions
      (fun _ x =>
        15 * UnionFind.tarjanPotentialAt d n (Partition.discrete n) (stateOfMem b n x.mem))
      (fun p o => scaledCharge (UnionFind.tarjanChargeAt d n) p o + 2) :=
  (implAtStandard d hfit).toAmortized (recodingOf (b := b) (n := n)) (fun _ _ _ _ => trivial)

/-! ## Adaptive-client `O(m α(m, n))` and dense `O(m)` instruction bounds -/

private theorem stateOfMem_eq_init_of_rep_discrete {w b n : ℕ} {x₀ : Data 17}
    (hr₀ : Rep b n w (Partition.discrete n) x₀) :
    stateOfMem b n x₀.mem = UnionFind.init n := by
  set s := stateOfMem b n x₀.mem
  have hm := hr₀.matchesState
  have hnc : x₀.mem b = n :=
    hm.numComp_eq.trans (hr₀.uf_rep.numComp_eq.trans (Partition.numComponents_discrete n))
  have hpar : ∀ i < n, s.uf.parent i = i := fun i hi => by
    have hp_lt : s.uf.parent i < n := by
      have := s.size_eq
      have := (s.uf.parent_lt i).mpr (by omega)
      omega
    have heq : s.uf.Equiv i (s.uf.parent i) := (Batteries.UnionFind.rootD_parent s.uf i).symm
    have hrel := (hr₀.uf_rep.rel_iff_equiv ⟨i, hi⟩ ⟨s.uf.parent i, hp_lt⟩).mpr heq
    exact (congrArg Fin.val (Partition.rel_discrete_eq_true.mp hrel)).symm
  have hrk : ∀ i < n, s.uf.rank i = 0 := fun i hi => by
    have hsub : UnionFind.equivClass s.uf i ⊆ {i} := fun j hj => by
      obtain ⟨hj_lt, hroot⟩ := UnionFind.mem_equivClass.mp hj
      have hj_n : j < n := s.size_eq ▸ hj_lt
      have heq : s.uf.Equiv j i :=
        hroot.trans (Batteries.UnionFind.rootD_eq_self.mpr (hpar i hi)).symm
      have hrel := (hr₀.uf_rep.rel_iff_equiv ⟨j, hj_n⟩ ⟨i, hi⟩).mpr heq
      exact Finset.mem_singleton.mpr (congrArg Fin.val (Partition.rel_discrete_eq_true.mp hrel))
    have h2pow : 2 ^ s.uf.rank i ≤ 1 :=
      (hr₀.uf_rep.validRank (s.size_eq.symm ▸ hi) (hpar i hi)).trans
        ((Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton, le_refl]))
    cases h : s.uf.rank i with
    | zero => rfl
    | succ k =>
      rw [h, Nat.pow_succ] at h2pow
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
  exact (MatchesState.init hnc
    (fun i hi => (hm.parent_eq i hi).trans (hpar i hi))
    (fun i hi => (hm.rank_eq i hi).trans (hrk i hi))).stateOfMem_eq

/-- Algebraic combination step for the scaled two-parameter Tarjan bound when `n ≤ m`:
absorbing the initial rank-shifted potential `15 * n * α(m, n) * max 1 (m / n + 1)` into
`m * (30 * α(m, n))` turns per-operation charge `45 * α(m, n) + (51 + c)` into
`m * (75 * α(m, n) + (51 + c))`. -/
theorem tarjan_two_param_combine (m n c : ℕ) (hge : n ≤ m) :
    m * (45 * Nat.inverseAckermannTwo m n + (51 + c)) +
        15 * (n * (Nat.inverseAckermannTwo m n * max 1 (m / n + 1))) ≤
      m * (75 * Nat.inverseAckermannTwo m n + (51 + c)) := by
  set α := Nat.inverseAckermannTwo m n
  have hnd : n * max 1 (m / n + 1) ≤ 2 * m := by
    have hdiv : n * (m / n) ≤ m := Nat.mul_div_le m n
    rw [max_eq_right (Nat.succ_pos _), Nat.mul_add, Nat.mul_one]
    omega
  have hinit : 15 * (n * (α * max 1 (m / n + 1))) ≤ m * (30 * α) := by
    calc
      15 * (n * (α * max 1 (m / n + 1))) = 15 * ((n * max 1 (m / n + 1)) * α) := by ring
      _ ≤ 15 * ((2 * m) * α) := Nat.mul_le_mul_left 15 (Nat.mul_le_mul_right α hnd)
      _ = m * (30 * α) := by ring
  calc
    m * (45 * α + (51 + c)) + 15 * (n * (α * max 1 (m / n + 1)))
        ≤ m * (45 * α + (51 + c)) + m * (30 * α) := Nat.add_le_add_left hinit _
    _ = m * (75 * α + (51 + c)) := by ring

/-- Unregistered Word-RAM two-parameter `O(m α(m, n))` adaptive-client step toward `#5441`
(not yet a registered cited endpoint of [Tarjan1975] or [CLRS2009] §21.4):
from any machine state `x₀` satisfying `Rep b n w (Partition.discrete n) x₀`, the fixed
`dynamicProgram n` executes every adaptive client `client : (spec n).Client β` returning
`(spec n).clientResult (Partition.discrete n) client` within
`m * (75 * Nat.inverseAckermannTwo m n + 53)` total instructions (`m = history.length`). -/
theorem tarjan_client_two_param {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {β : Type*} (client : (spec n).Client β) {x₀ : Data 17}
    (hr₀ : Rep b n w (Partition.discrete n) x₀) :
    let m := ((spec n).clientHistory (Partition.discrete n) client).length
    ∃ y traces,
      DataStructure.Executes ((dynamicProgram n).ExecOp w) client x₀
        ((spec n).clientResult (Partition.discrete n) client) y traces ∧
      Rep b n w ((spec n).clientState (Partition.discrete n) client) y ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
        m * (75 * Nat.inverseAckermannTwo m n + 53) := by
  intro m
  have hinit_mem : stateOfMem b n x₀.mem = UnionFind.init n :=
    stateOfMem_eq_init_of_rep_discrete hr₀
  have hv := (spec n).validHistory_of_forall_valid (fun _ _ => trivial)
    (Partition.discrete n) ((spec n).clientHistory (Partition.discrete n) client)
  rcases Nat.lt_or_ge m n with hlt | hge
  · obtain ⟨y, traces, he, hr_y, htot⟩ :=
      (implStandard hfit).run_client_amortized (recodingOf (b := b) (n := n))
        (fun _ _ _ _ => trivial) client hr₀ hv
    refine ⟨y, traces, he, hr_y, ?_⟩
    have hcost := (spec n).totalCost_le_length_mul _ _
      (fun p o _ => Nat.add_le_add_right (scaledCharge_tarjan_le n p o) 2) hv
    rw [Nat.inverseAckermannTwo_of_lt hlt]
    change DataStructure.total DynamicProgram.OperationTrace.instructions traces + _ ≤
      (spec n).totalCost (fun p o => scaledCharge (UnionFind.tarjanCharge n) p o + 2)
        (Partition.discrete n) _ +
        15 * UnionFind.tarjanPotential n (Partition.discrete n) (stateOfMem b n x₀.mem) at htot
    rw [hinit_mem, UnionFind.tarjanPotential_init, Nat.mul_zero, Nat.add_zero] at htot
    exact (Nat.le_add_right _ _).trans (htot.trans hcost)
  · let d := m / n + 1
    obtain ⟨y, traces, he, hr_y, htot⟩ :=
      (implAtStandard d hfit).run_client_amortized (recodingOf (b := b) (n := n))
        (fun _ _ _ _ => trivial) client hr₀ hv
    refine ⟨y, traces, he, hr_y, ?_⟩
    have hcost := (spec n).totalCost_le_length_mul _ _
      (fun p o _ => Nat.add_le_add_right (scaledCharge_tarjanAt_le d n p o) 2) hv
    change DataStructure.total DynamicProgram.OperationTrace.instructions traces + _ ≤
      (spec n).totalCost (fun p o => scaledCharge (UnionFind.tarjanChargeAt d n) p o + 2)
        (Partition.discrete n) _ +
        15 * UnionFind.tarjanPotentialAt d n (Partition.discrete n) (stateOfMem b n x₀.mem) at htot
    rw [hinit_mem, UnionFind.tarjanPotentialAt_init] at htot
    have hstep := (Nat.le_add_right _ _).trans (htot.trans (Nat.add_le_add_right hcost _))
    exact hstep.trans (tarjan_two_param_combine m n 2 hge)

/-- Unregistered Word-RAM end-to-end adaptive-client step toward `#5441`
with charged `O(n)` fresh initialization on zeroed `[b, b + 2 * n + 1)`: `initFresh` runs in
`≤ 5 * n + 11` instructions and `dynamicProgram n` runs `client` in `≤ m * (75 * α(m, n) + 53)`
instructions. -/
theorem tarjan_initFresh_client_two_param {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {d₀ : Data 17} (hd₀ : d₀.Bounded w) (hfr : d₀.regs rFrontier = b) (hn : d₀.regs rLen = n)
    (hzero : ∀ a ∈ (Block.mk b (2 * n + 1)).footprint, d₀.mem a = 0)
    {β : Type*} (client : (spec n).Client β) :
    let m := ((spec n).clientHistory (Partition.discrete n) client).length
    ∃ x₀ y traces,
      ExecWithin w subroutineCode.toStandard.initFresh d₀ x₀ (5 * n + 11) ∧
      Modifies (Block.mk b (2 * n + 1)).footprint d₀.mem x₀.mem ∧
      DataStructure.Executes ((dynamicProgram n).ExecOp w) client x₀
        ((spec n).clientResult (Partition.discrete n) client) y traces ∧
      Rep b n w ((spec n).clientState (Partition.discrete n) client) y ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
        m * (75 * Nat.inverseAckermannTwo m n + 53) := by
  obtain ⟨x₁, he₁, hmem₁, hb₁, hfr₁, hn₁⟩ := allocSpanCode_exec hfit hfr hn
  have hbdd₁ : x₁.Bounded w := he₁.bounded hd₀
  have hzero₁ : ∀ a ∈ (Block.mk b (2 * n + 1)).footprint, x₁.mem a = 0 := fun a ha =>
    hmem₁.symm ▸ hzero a ha
  obtain ⟨x₀, he₂, _, hr₀, _, hmod₀⟩ := initSetupCode_exec hfit hbdd₁ hb₁ hfr₁ hn₁ hzero₁
  obtain ⟨y, traces, he_cl, hr_y, htot⟩ := tarjan_client_two_param hfit client hr₀
  refine ⟨x₀, y, traces, ((he₁.seq he₂).mono (by omega)).mapSimulates .exactStandard,
    hmem₁ ▸ hmod₀, he_cl, hr_y, htot⟩

/-- Unregistered Word-RAM end-to-end adaptive-client step toward `#5441`
with charged `O(n)` dirty-memory initialization on arbitrary `w`-bounded memory: `initClear` runs
in `≤ 13 * n + 21` instructions and `dynamicProgram n` runs `client` in
`≤ m * (75 * α(m, n) + 53)` instructions. -/
theorem tarjan_initClear_client_two_param {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {d₀ : Data 17} (hd₀ : d₀.Bounded w) (hfr : d₀.regs rFrontier = b) (hn : d₀.regs rLen = n)
    {β : Type*} (client : (spec n).Client β) :
    let m := ((spec n).clientHistory (Partition.discrete n) client).length
    ∃ x₀ y traces,
      ExecWithin w subroutineCode.toStandard.initClear d₀ x₀ (13 * n + 21) ∧
      Modifies (Block.mk b (2 * n + 1)).footprint d₀.mem x₀.mem ∧
      DataStructure.Executes ((dynamicProgram n).ExecOp w) client x₀
        ((spec n).clientResult (Partition.discrete n) client) y traces ∧
      Rep b n w ((spec n).clientState (Partition.discrete n) client) y ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
        m * (75 * Nat.inverseAckermannTwo m n + 53) := by
  obtain ⟨x₁, he₁, hmem₁, hb₁, hfr₁, hn₁⟩ := allocSpanCode_exec hfit hfr hn
  obtain ⟨x₂, he₂, hbdd₂, hb₂, hfr₂, hpar₂, hzero₂, hmod₂⟩ :=
    subroutineCode.zeroFillCode_exec (params := ![n]) (impl hfit).clear_nodup
      (impl hfit).params_not_clear (impl hfit).incCur_eval (he₁.bounded hd₀) hb₁ hfr₁
      (fun j => by fin_cases j; exact hn₁)
  obtain ⟨x₀, he₃, _, hr₀, _, hmod₃⟩ :=
    initSetupCode_exec hfit hbdd₂ hb₂ hfr₂ (hpar₂ 0) hzero₂
  obtain ⟨y, traces, he_cl, hr_y, htot⟩ := tarjan_client_two_param hfit client hr₀
  have hmod : Modifies (Block.mk b (2 * n + 1)).footprint d₀.mem x₀.mem := by
    rw [hmem₁] at hmod₂
    simpa only [Finset.union_self] using hmod₂.trans hmod₃
  refine ⟨x₀, y, traces, ((he₁.seq (he₂.seq he₃)).mono (by omega)).mapSimulates .exactStandard,
    hmod, he_cl, hr_y, htot⟩

/-- Dense linear `O(m)` Word-RAM instruction corollary of `tarjan_client_two_param` (step toward
`#5441`): whenever `n * Nat.log 2 n ≤ m`, total operation instructions of
`dynamicProgram n` are at most `128 * m`. -/
theorem tarjan_client_linear_of_dense {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {β : Type*} (client : (spec n).Client β) {x₀ : Data 17}
    (hr₀ : Rep b n w (Partition.discrete n) x₀)
    (hdense : n * Nat.log 2 n ≤ ((spec n).clientHistory (Partition.discrete n) client).length) :
    ∃ y traces,
      DataStructure.Executes ((dynamicProgram n).ExecOp w) client x₀
        ((spec n).clientResult (Partition.discrete n) client) y traces ∧
      Rep b n w ((spec n).clientState (Partition.discrete n) client) y ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
        128 * ((spec n).clientHistory (Partition.discrete n) client).length := by
  obtain ⟨y, traces, he, hr_y, htot⟩ := tarjan_client_two_param hfit client hr₀
  rw [Nat.inverseAckermannTwo_eq_one_of_mul_log_le hdense] at htot
  exact ⟨y, traces, he, hr_y, by omega⟩

/-! ## Flat-program `RunsOps` theorems with charged `O(n)` initialization -/

private theorem runsOps_of_implAt {w b n d : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    ∀ {s₁ s₂ : Partition n} {x₁ x₂ : Data 17} {ops : List (Op n)} {tr : (spec n).Transcript}
      {t : ℕ},
      (implAt d hfit).RunsOps (implAt d hfit).prepareRegs s₁ x₁ ops tr s₂ x₂ t →
      (impl hfit).RunsOps (impl hfit).prepareRegs s₁ x₁ ops tr s₂ x₂ t
  | _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, _, .cons hrun hhalt hstep hdec hmod hrest =>
      .cons hrun hhalt hstep hdec hmod (runsOps_of_implAt hfit hrest)

private theorem run_ops_time_lt {n t_ops pot : ℕ} {ops : List (Op n)}
    (hlt : ops.length < n)
    (hv : (spec n).ValidHistory (Partition.discrete n) ops)
    (ht : t_ops + pot ≤
      (spec n).totalCost (fun p o => scaledCharge (UnionFind.tarjanCharge n) p o + 1)
        (Partition.discrete n) ops + 0) :
    t_ops ≤ ops.length * (75 * Nat.inverseAckermannTwo ops.length n + 52) := by
  have hcost := (spec n).totalCost_le_length_mul _ _
    (fun p o _ => Nat.add_le_add_right (scaledCharge_tarjan_le n p o) 1) hv
  rw [Nat.inverseAckermannTwo_of_lt hlt]
  rw [Nat.add_zero] at ht
  exact (Nat.le_add_right _ _).trans (ht.trans hcost)

private theorem run_ops_time_ge {n t_ops pot : ℕ} {ops : List (Op n)}
    (hge : n ≤ ops.length)
    (hv : (spec n).ValidHistory (Partition.discrete n) ops)
    (ht : t_ops + pot ≤
      (spec n).totalCost
        (fun p o => scaledCharge (UnionFind.tarjanChargeAt (ops.length / n + 1) n) p o + 1)
        (Partition.discrete n) ops +
        15 * (n * (Nat.inverseAckermannAt (ops.length / n + 1) n * max 1 (ops.length / n + 1)))) :
    t_ops ≤ ops.length * (75 * Nat.inverseAckermannTwo ops.length n + 52) := by
  have hcost := (spec n).totalCost_le_length_mul _ _
    (fun p o _ => Nat.add_le_add_right (scaledCharge_tarjanAt_le (ops.length / n + 1) n p o) 1) hv
  exact ((Nat.le_add_right _ _).trans (ht.trans (Nat.add_le_add_right hcost _))).trans
    (tarjan_two_param_combine ops.length n 1 hge)

/-- Unregistered flat-program sequence execution step over `Basis.exact` toward `#5441`
with fresh zeroed-memory initialization: `subroutineCode.initFreshProg` runs in
`t_init ≤ 5 * n + 11` steps and `subroutineCode.opProg` serves `ops` in
`t_ops ≤ ops.length * (75 * Nat.inverseAckermannTwo ops.length n + 52)` total instructions
(including every operation's trailing `halt`). -/
theorem tarjan_run_ops_fresh {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {d₀ : Data 17} (hd₀ : d₀.Bounded w) (hfr : d₀.regs rFrontier = b) (hn : d₀.regs rLen = n)
    (hzero : ∀ a ∈ (Block.mk b (2 * n + 1)).footprint, d₀.mem a = 0)
    (ops : List (Op n)) :
    ∃ pc₀ x₀ t_init z t_ops,
      Runs w subroutineCode.initFreshProg ⟨0, d₀⟩ ⟨pc₀, x₀⟩ t_init ∧
      (∃ out, step w subroutineCode.initFreshProg ⟨pc₀, x₀⟩ = .halt out) ∧
      Modifies (Block.mk b (2 * n + 1)).footprint d₀.mem x₀.mem ∧
      (impl hfit).RunsOps (impl hfit).prepareRegs (Partition.discrete n) x₀ ops
        ((spec n).canonicalTranscript (Partition.discrete n) ops)
        ((spec n).run (Partition.discrete n) ops).1 z t_ops ∧
      Rep b n w ((spec n).run (Partition.discrete n) ops).1 z ∧
      t_init ≤ 5 * n + 11 ∧
      t_ops ≤ ops.length * (75 * Nat.inverseAckermannTwo ops.length n + 52) := by
  have hv := (spec n).validHistory_of_forall_valid (fun _ _ => trivial) (Partition.discrete n) ops
  have hpar : ∀ j : Fin 1, d₀.regs (subroutineCode.initParams j) = (![n] : Fin 1 → ℕ) j :=
    fun j => by fin_cases j; exact hn
  rcases Nat.lt_or_ge ops.length n with hlt | hge
  · obtain ⟨pc₀, x₀, t_init, z, t_ops, hr₀, hh₀, hm₀, hops, hrep, ht_init, ht_ops⟩ :=
      (impl hfit).run_ops_exact_fresh_ofFn hd₀ hfr hpar hzero ops hv
    exact ⟨pc₀, x₀, t_init, z, t_ops, hr₀, hh₀, hm₀, hops, hrep, by
      dsimp only [SubroutineBase.initTime, impl, implOfAmortized] at ht_init; omega,
      run_ops_time_lt hlt hv ht_ops⟩
  · obtain ⟨pc₀, x₀, t_init, z, t_ops, hr₀, hh₀, hm₀, hops, hrep, ht_init, ht_ops⟩ :=
      (implAt (ops.length / n + 1) hfit).run_ops_exact_fresh_ofFn hd₀ hfr hpar hzero ops hv
    exact ⟨pc₀, x₀, t_init, z, t_ops, hr₀, hh₀, hm₀, runsOps_of_implAt hfit hops, hrep, by
      dsimp only [SubroutineBase.initTime, implAt, implOfAmortized] at ht_init; omega,
      run_ops_time_ge hge hv ht_ops⟩

/-- Unregistered flat-program sequence execution step over `Basis.exact` toward `#5441`
with dirty-memory reusable initialization: `subroutineCode.initClearProg` runs in
`t_init ≤ 13 * n + 21` steps on arbitrary `w`-bounded memory and `subroutineCode.opProg` serves
`ops` in `t_ops ≤ ops.length * (75 * Nat.inverseAckermannTwo ops.length n + 52)` total
instructions. -/
theorem tarjan_run_ops_reusable {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {d₀ : Data 17} (hd₀ : d₀.Bounded w) (hfr : d₀.regs rFrontier = b) (hn : d₀.regs rLen = n)
    (ops : List (Op n)) :
    ∃ pc₀ x₀ t_init z t_ops,
      Runs w subroutineCode.initClearProg ⟨0, d₀⟩ ⟨pc₀, x₀⟩ t_init ∧
      (∃ out, step w subroutineCode.initClearProg ⟨pc₀, x₀⟩ = .halt out) ∧
      Modifies (Block.mk b (2 * n + 1)).footprint d₀.mem x₀.mem ∧
      (impl hfit).RunsOps (impl hfit).prepareRegs (Partition.discrete n) x₀ ops
        ((spec n).canonicalTranscript (Partition.discrete n) ops)
        ((spec n).run (Partition.discrete n) ops).1 z t_ops ∧
      Rep b n w ((spec n).run (Partition.discrete n) ops).1 z ∧
      t_init ≤ 13 * n + 21 ∧
      t_ops ≤ ops.length * (75 * Nat.inverseAckermannTwo ops.length n + 52) := by
  have hv := (spec n).validHistory_of_forall_valid (fun _ _ => trivial) (Partition.discrete n) ops
  have hpar : ∀ j : Fin 1, d₀.regs (subroutineCode.initParams j) = (![n] : Fin 1 → ℕ) j :=
    fun j => by fin_cases j; exact hn
  rcases Nat.lt_or_ge ops.length n with hlt | hge
  · obtain ⟨pc₀, x₀, t_init, z, t_ops, hr₀, hh₀, hm₀, hops, hrep, ht_init, ht_ops⟩ :=
      (impl hfit).run_ops_exact_reusable_ofFn hd₀ hfr hpar ops hv
    exact ⟨pc₀, x₀, t_init, z, t_ops, hr₀, hh₀, hm₀, hops, hrep, by
      dsimp only [SubroutineBase.initTime, impl, implOfAmortized] at ht_init; omega,
      run_ops_time_lt hlt hv ht_ops⟩
  · obtain ⟨pc₀, x₀, t_init, z, t_ops, hr₀, hh₀, hm₀, hops, hrep, ht_init, ht_ops⟩ :=
      (implAt (ops.length / n + 1) hfit).run_ops_exact_reusable_ofFn hd₀ hfr hpar ops hv
    exact ⟨pc₀, x₀, t_init, z, t_ops, hr₀, hh₀, hm₀, runsOps_of_implAt hfit hops, hrep, by
      dsimp only [SubroutineBase.initTime, implAt, implOfAmortized] at ht_init; omega,
      run_ops_time_ge hge hv ht_ops⟩

end Cslib.DataStructure.DisjointSet.WordRAM
