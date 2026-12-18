/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Basic
public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Crypto.Computational.Hybrid.Sequence
import CslibFrontier.Crypto.Game.PiHybrid
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.RealizePPT

/-!
# Partitioned Batch Single-Server cPIR: Interface & Parallel Privacy

Generic `P`-color partitioned batch single-server computational Private Information Retrieval
(cPIR) (relates to #12909). A partitioned database `PartitionedDB P ι β` stores `P` independent
color tables `ι c → β` queried in parallel via independent `SingleServerCPIR` instances
(`OracleComp.pi`), yielding:

* Exact zero-error (and additive `∑ c, δ c n` statistical) batch retrieval with zero placement
  failures.
* Additive raw and prefix-free framed wire communication bounds.
* Concrete `P`-fold parallel hybrid privacy (`≤ ∑ c, Adv_c`) with an explicit uniform strict-PPT
  certificate for the single-slot reduction `slotDistinguisher`, and asymptotic uniform strict-PPT
  privacy of prefix-free framed batch queries (`Turing.MultiTapeTM.encFinFn P encBits`).

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.PartitionedDB`,
  `Cslib.Crypto.Protocols.PIR.Computational.PartitionedDB.toBatchFn`: `P`-color partitioned
  database type and its lifting to a separable batch-indexed function.
* `Cslib.Crypto.Protocols.PIR.Computational.PartitionedCPIR`: bundle of `P` independent
  single-server cPIR protocols, one per color.
* `Cslib.Crypto.Protocols.PIR.Computational.batchQuery`,
  `Cslib.Crypto.Protocols.PIR.Computational.batchAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.batchReconstruct`,
  `Cslib.Crypto.Protocols.PIR.Computational.batchRun`,
  `Cslib.Crypto.Protocols.PIR.Computational.batchServerQuery`,
  `Cslib.Crypto.Protocols.PIR.Computational.batchServerQueryWord`: independent parallel batch
  algorithms built on `OracleComp.pi`.
* `Cslib.Crypto.Protocols.PIR.Computational.PartitionedCPIR.toSingleServerCPIR`: wraps a
  `PartitionedCPIR` into `SingleServerCPIR` via `encFinFn P encBits` framing.
* `Cslib.Crypto.Protocols.PIR.Computational.slotDistinguisher`: single-slot hybrid reduction for
  `P`-fold parallel composition.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_partitionedCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCorrectOn_toSingleServerCPIR`: exact zero-error
  batch retrieval.
* `Cslib.Crypto.Protocols.PIR.Computational.isStatCorrect_partitionedCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.isStatCorrectOn_toSingleServerCPIR`: statistical batch
  correctness with additive error `∑ c, δ c n`.
* `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_partitionedCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_toSingleServerCPIR`: additive raw and
  framed wire communication bounds.
* `Cslib.Crypto.Protocols.PIR.Computational.partitionedCPIR_parallel_advantage_le_sum`: concrete
  `P`-fold parallel hybrid bound (`≤ ∑ c, Adv_c`).
* `Cslib.Crypto.Protocols.PIR.Computational.isPPT_slotDistinguisher`: uniform strict-PPT
  certificate for `slotDistinguisher` on framed word distinguishers.
* `Cslib.Crypto.Protocols.PIR.Computational.isPPTOn_batchServerQueryWord`: uniform strict-PPT
  sampling of framed parallel queries.
* `Cslib.Crypto.Protocols.PIR.Computational.isCompPrivate_partitionedCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCompPrivate_toSingleServerCPIR`: asymptotic uniform
  strict-PPT privacy of framed parallel batch queries.

## Scope and modeling boundaries

* **Separable databases in `toSingleServerCPIR`**: `PartitionedCPIR` answers each color `c` using
  only its per-color database `D c : ι c → β`. To match `SingleServerCPIR`, `toSingleServerCPIR`
  extracts a `PartitionedDB` by fixing an arbitrary default tuple on off-diagonal coordinates (and
  returns `[]` if the index product is empty). Exact correctness (`isCorrectOn_toSingleServerCPIR`)
  holds on all lifted databases `D.toBatchFn`, while `IsCompPrivate` and `HasCommBound` hold
  unconditionally.
* **Fixed partition count `P`**: The number of colors `P : ℕ` is fixed outside the security
  parameter `n : ℕ`, matching `SingleServerCPIR`. The concrete hybrid bound holds for all `P`, and
  the asymptotic PPT theorems apply for every fixed `P`. Flat-database partitioning, two-hop
  adaptive sequential composition, and concrete LWE/SimplePIR instantiations follow in a
  subsequent module (#12909).

## References

This module is an **original** partitioned batch-cPIR formalization built atop
`CslibFrontier.Crypto.Protocols.PIR.Computational.Basic`, extending the single-server cPIR
framework of [KushilevitzOstrovsky1997].

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

/-! ### `PartitionedCPIR` Interface -/

private theorem frames_getD_encFinFn {P : ℕ} (ws : Fin P → List Bool) :
    (fun c : Fin P => (frames (encFinFn P encBits ws)).getD c.val []) = ws :=
  funext fun c => by
    simp only [encFinFn_apply, frames_encList, List.map_id'' encBits_apply, List.getD_ofFn]

/-- A `P`-color partitioned database storing an independent table `ι c → β` for each color
`c : Fin P`. -/
abbrev PartitionedDB (P : ℕ) (ι : Fin P → Type) (β : Type := Bool) : Type :=
  (c : Fin P) → (ι c → β)

/-- Lift a partitioned database `D : PartitionedDB P ι β` to a separable batch-lookup function
mapping a batch index tuple `idx` to the retrieved tuple `fun c => D c (idx c)`. -/
@[expose] def PartitionedDB.toBatchFn {P : ℕ} {ι : Fin P → Type} {β : Type}
    (D : PartitionedDB P ι β) : ((c : Fin P) → ι c) → (Fin P → β) :=
  fun idx c => D c (idx c)

/-- A partitioned batch single-server cPIR scheme across `P` colors, bundling one
`SingleServerCPIR` instance per color `c : Fin P`. -/
structure PartitionedCPIR (P : ℕ) (ι : Fin P → Type) (β : Type := Bool) where
  /-- Per-color single-server cPIR protocol. -/
  proto : (c : Fin P) → SingleServerCPIR (ι c) β

section Layer1

variable {P : ℕ} {ι : Fin P → Type} {β : Type}

/-- Independent parallel batch query generation: samples `(proto c).query n (idx c)`
independently across all colors `c : Fin P` via `OracleComp.pi`. -/
def batchQuery (S : PartitionedCPIR P ι β) (n : ℕ) (idx : (c : Fin P) → ι c) :
    ProbComp (((c : Fin P) → List Bool) × ((c : Fin P) → List Bool)) :=
  (fun r => (fun c => (r c).1, fun c => (r c).2)) <$>
    OracleComp.pi fun c => (S.proto c).query n (idx c)

/-- Independent parallel batch server answer: runs `(proto c).answer n (D c) (qs c)` on each
color table `D c`. -/
@[expose] def batchAnswer (S : PartitionedCPIR P ι β) (n : ℕ) (D : PartitionedDB P ι β)
    (qs : (c : Fin P) → List Bool) : (c : Fin P) → List Bool :=
  fun c => (S.proto c).answer n (D c) (qs c)

/-- Independent parallel batch client reconstruction: runs `(proto c).reconstruct` at each color
`c : Fin P`. -/
@[expose] def batchReconstruct (S : PartitionedCPIR P ι β) (n : ℕ) (idx : (c : Fin P) → ι c)
    (st ans : (c : Fin P) → List Bool) : (c : Fin P) → β :=
  fun c => (S.proto c).reconstruct n (idx c) (st c) (ans c)

/-- End-to-end one-round execution of a `PartitionedCPIR` scheme. -/
def batchRun (S : PartitionedCPIR P ι β) (n : ℕ) (D : PartitionedDB P ι β)
    (idx : (c : Fin P) → ι c) : ProbComp ((c : Fin P) → β) := do
  let stq ← batchQuery S n idx
  return batchReconstruct S n idx stq.1 (batchAnswer S n D stq.2)

/-- Tuple of server queries emitted by `batchQuery`. -/
def batchServerQuery (S : PartitionedCPIR P ι β) (n : ℕ) (idx : (c : Fin P) → ι c) :
    ProbComp ((c : Fin P) → List Bool) :=
  Prod.snd <$> batchQuery S n idx

/-- Prefix-free wire-encoded batch server query `encFinFn P encBits qs`. -/
def batchServerQueryWord (S : PartitionedCPIR P ι β) (n : ℕ)
    (idx : (c : Fin P) → ι c) : ProbComp (List Bool) :=
  encFinFn P encBits <$> batchServerQuery S n idx

/-- Equation lemma for `batchServerQueryWord`. -/
theorem batchServerQueryWord_eq (S : PartitionedCPIR P ι β) (n : ℕ)
    (idx : (c : Fin P) → ι c) :
    batchServerQueryWord S n idx = encFinFn P encBits <$> batchServerQuery S n idx := by rfl

/-- Evaluating `batchServerQuery` agrees with independent `OracleComp.pi` sampling of per-color
`serverQuery` programs. -/
theorem eval_batchServerQuery (S : PartitionedCPIR P ι β) (n : ℕ) (idx : (c : Fin P) → ι c) :
    ProbComp.eval (batchServerQuery S n idx) =
      ProbComp.eval (OracleComp.pi fun c => (S.proto c).serverQuery n (idx c)) := by
  simp only [batchServerQuery, batchQuery, Functor.map_map, ProbComp.eval_map]
  have hsq : (fun c => (S.proto c).serverQuery n (idx c)) =
      fun c => Prod.snd <$> (S.proto c).query n (idx c) :=
    funext fun c => SingleServerCPIR.serverQuery_eq _ _ _
  rw [hsq]
  exact (ProbComp.eval_pi_map (fun c => (S.proto c).query n (idx c)) (fun _ => Prod.snd)).symm

/-- Evaluating `batchRun` agrees with independent `OracleComp.pi` execution of per-color `run`
programs. -/
theorem eval_batchRun (S : PartitionedCPIR P ι β) (n : ℕ) (D : PartitionedDB P ι β)
    (idx : (c : Fin P) → ι c) :
    ProbComp.eval (batchRun S n D idx) =
      ProbComp.eval (OracleComp.pi fun c => (S.proto c).run n (D c) (idx c)) := by
  have hrun : ∀ c, (S.proto c).run n (D c) (idx c) =
      (fun rq : List Bool × List Bool =>
        (S.proto c).reconstruct n (idx c) rq.1 ((S.proto c).answer n (D c) rq.2)) <$>
        (S.proto c).query n (idx c) := by
    intro c
    rw [SingleServerCPIR.run_eq, bind_pure_comp]
  simp only [hrun, ProbComp.eval_pi_map, batchRun, batchQuery, bind_pure_comp, Functor.map_map,
    ProbComp.eval_map]
  rfl

/-- Support characterization for `batchQuery`. -/
theorem mem_support_batchQuery_iff (S : PartitionedCPIR P ι β) (n : ℕ) (idx : (c : Fin P) → ι c)
    (st qs : (c : Fin P) → List Bool) :
    (st, qs) ∈ (ProbComp.eval (batchQuery S n idx)).support ↔
      ∀ c, (st c, qs c) ∈ (ProbComp.eval ((S.proto c).query n (idx c))).support := by
  simp only [batchQuery, ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.mem_support_pi_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨r, hr, rfl, rfl⟩ c
    exact hr c
  · intro h
    exact ⟨fun c => (st c, qs c), h, rfl, rfl⟩

open Classical in
/-- Wrap a `PartitionedCPIR` into a `SingleServerCPIR` using prefix-free `encFinFn P encBits`
framing for client state, queries, and answers (decoded via `frames` with `[]` default on
truncated inputs). On a database `F : ((c : Fin P) → ι c) → (Fin P → β)`, `answer` extracts a
separable `PartitionedDB` by fixing an arbitrary default index tuple on off-diagonal coordinates
(and returns `[]` if `(c : Fin P) → ι c` is empty). On every lifted database `D.toBatchFn`, this
recovers `batchAnswer S n D` identically. -/
noncomputable def PartitionedCPIR.toSingleServerCPIR (S : PartitionedCPIR P ι β) :
    SingleServerCPIR ((c : Fin P) → ι c) (Fin P → β) where
  query n idx :=
    (fun p => (encFinFn P encBits p.1, encFinFn P encBits p.2)) <$> batchQuery S n idx
  answer n F qWord :=
    if h : Nonempty ((c : Fin P) → ι c) then
      let dflt := Classical.choice h
      let D : PartitionedDB P ι β := fun c x => F (Function.update dflt c x) c
      encFinFn P encBits (batchAnswer S n D fun c => (frames qWord).getD c.val [])
    else
      []
  reconstruct n idx stWord ansWord :=
    batchReconstruct S n idx
      (fun c => (frames stWord).getD c.val [])
      (fun c => (frames ansWord).getD c.val [])

/-- The server query marginal of `S.toSingleServerCPIR` is `batchServerQueryWord S`. -/
theorem eval_serverQuery_toSingleServerCPIR (S : PartitionedCPIR P ι β) (n : ℕ)
    (idx : (c : Fin P) → ι c) :
    ProbComp.eval (S.toSingleServerCPIR.serverQuery n idx) =
      ProbComp.eval (batchServerQueryWord S n idx) := by
  rw [SingleServerCPIR.serverQuery_eq]
  simp only [PartitionedCPIR.toSingleServerCPIR, batchServerQueryWord, batchServerQuery,
    Functor.map_map]

/-- Executing `S.toSingleServerCPIR` on a lifted partitioned database `D.toBatchFn` has the exact
same output distribution as `batchRun S n D idx`. -/
theorem eval_run_toSingleServerCPIR (S : PartitionedCPIR P ι β) (n : ℕ)
    (D : PartitionedDB P ι β) (idx : (c : Fin P) → ι c) :
    ProbComp.eval (S.toSingleServerCPIR.run n D.toBatchFn idx) =
      ProbComp.eval (batchRun S n D idx) := by
  have hne : Nonempty ((c : Fin P) → ι c) := ⟨idx⟩
  rw [SingleServerCPIR.run_eq]
  simp only [PartitionedCPIR.toSingleServerCPIR, hne, ↓reduceDIte, batchRun, pmf_norm]
  congr 1 with stq
  have hdb : (fun (c : Fin P) (x : ι c) =>
      D.toBatchFn (Function.update (Classical.choice hne) c x) c) = D := by
    funext c x
    simp [PartitionedDB.toBatchFn]
  simp only [frames_getD_encFinFn, hdb]

/-- Exact zero-error batch correctness: if every per-color protocol is perfectly correct,
`batchRun` deterministically outputs `fun c => D c (idx c)` with zero placement or retrieval
failures. -/
theorem isCorrect_partitionedCPIR (S : PartitionedCPIR P ι β)
    (h : ∀ c, (S.proto c).IsCorrect) :
    ∀ n D idx, ProbComp.eval (batchRun S n D idx) = PMF.pure (fun c => D c (idx c)) := by
  intro n D idx
  rw [eval_batchRun]
  have hcongr : ProbComp.eval (OracleComp.pi fun c => (S.proto c).run n (D c) (idx c)) =
      ProbComp.eval (OracleComp.pi fun c => (pure (D c (idx c)) : ProbComp β)) :=
    ProbComp.eval_pi_congr fun c => by rw [h c n (D c) (idx c), ProbComp.eval_pure]
  rw [hcongr, ProbComp.eval_pi_pure]

/-- `S.toSingleServerCPIR` is perfectly correct on every lifted partitioned database `D.toBatchFn`
whenever every per-color protocol is perfectly correct. -/
theorem isCorrectOn_toSingleServerCPIR (S : PartitionedCPIR P ι β)
    (h : ∀ c, (S.proto c).IsCorrect) (D : PartitionedDB P ι β) :
    S.toSingleServerCPIR.IsCorrectOn D.toBatchFn := fun n idx => by
  rw [eval_run_toSingleServerCPIR, isCorrect_partitionedCPIR S h n D idx]
  rfl

/-- Statistical batch correctness: if each per-color protocol has retrieval error at most `δ c n`,
the joint batch output is within statistical distance `∑ c, δ c n` of
`PMF.pure (fun c => D c (idx c))`. -/
theorem isStatCorrect_partitionedCPIR (S : PartitionedCPIR P ι β) {δ : Fin P → ℕ → ℝ≥0}
    (h : ∀ c, (S.proto c).IsStatCorrect (δ c)) :
    ∀ n D idx,
      CloseTo (ProbComp.eval (batchRun S n D idx)) (PMF.pure (fun c => D c (idx c)))
        ((∑ c : Fin P, δ c n : ℝ≥0) : ℝ≥0∞) := by
  intro n D idx
  rw [eval_batchRun, ← ProbComp.eval_pi_pure (fun c => D c (idx c)),
    ProbComp.eval_pi_eq_piFin, ProbComp.eval_pi_eq_piFin]
  have hsum : ((∑ c : Fin P, δ c n : ℝ≥0) : ℝ≥0∞) = ∑ c : Fin P, (δ c n : ℝ≥0∞) := by
    push_cast
    rfl
  rw [hsum]
  exact CloseTo.piFin_sum fun c => by simpa only [ProbComp.eval_pure] using h c n (D c) (idx c)

/-- `S.toSingleServerCPIR` is statistically correct with error `∑ c, δ c n` on every lifted
partitioned database `D.toBatchFn`. -/
theorem isStatCorrectOn_toSingleServerCPIR (S : PartitionedCPIR P ι β) {δ : Fin P → ℕ → ℝ≥0}
    (h : ∀ c, (S.proto c).IsStatCorrect (δ c)) (D : PartitionedDB P ι β) :
    S.toSingleServerCPIR.IsStatCorrectOn D.toBatchFn (fun n => ∑ c : Fin P, δ c n) :=
  fun n idx => by
    rw [eval_run_toSingleServerCPIR]
    exact isStatCorrect_partitionedCPIR S h n D idx

/-- Additive batch communication bound: the sum of unframed query and answer bit lengths across
all `P` colors is at most `∑ c, B c n`. -/
theorem hasCommBound_partitionedCPIR (S : PartitionedCPIR P ι β) {B : Fin P → ℕ → ℕ}
    (hB : ∀ c, (S.proto c).HasCommBound (B c)) (n : ℕ) (D : PartitionedDB P ι β)
    (idx : (c : Fin P) → ι c) (st qs : (c : Fin P) → List Bool)
    (hsupp : (st, qs) ∈ (ProbComp.eval (batchQuery S n idx)).support) :
    ∑ c : Fin P, ((qs c).length + (batchAnswer S n D qs c).length) ≤ ∑ c : Fin P, B c n := by
  rw [mem_support_batchQuery_iff] at hsupp
  exact Finset.sum_le_sum fun c _ => hB c n (D c) (idx c) (st c) (qs c) (hsupp c)

/-- Framed worst-case communication bound for `S.toSingleServerCPIR` (holding on all databases `F`,
not only separable ones). -/
theorem hasCommBound_toSingleServerCPIR (S : PartitionedCPIR P ι β) {B : Fin P → ℕ → ℕ}
    (hB : ∀ c, (S.proto c).HasCommBound (B c)) :
    S.toSingleServerCPIR.HasCommBound (fun n => ∑ c : Fin P, (2 * B c n + 2)) := by
  intro n F idx stWord qWord hsupp
  have hne : Nonempty ((c : Fin P) → ι c) := ⟨idx⟩
  simp only [PartitionedCPIR.toSingleServerCPIR, ProbComp.eval_map, PMF.mem_support_map_iff,
    Prod.mk.injEq] at hsupp
  obtain ⟨⟨st, qs⟩, hstq, rfl, rfl⟩ := hsupp
  simp only [PartitionedCPIR.toSingleServerCPIR, hne, ↓reduceDIte, frames_getD_encFinFn,
    length_encFinFn, encBits_apply, ← Finset.sum_add_distrib]
  let D : PartitionedDB P ι β := fun c x => F (Function.update (Classical.choice hne) c x) c
  rw [mem_support_batchQuery_iff] at hstq
  refine Finset.sum_le_sum fun c _ => ?_
  have hc := hB c n (D c) (idx c) (st c) (qs c) (hstq c)
  change 2 * (qs c).length + 1 + (2 * ((S.proto c).answer n (D c) (qs c)).length + 1) ≤
    2 * B c n + 2
  omega

end Layer1

/-! ### `P`-Fold Parallel Privacy -/

section Layer2

variable {P : ℕ} {ι : Fin P → Type} {β : Type}

/-- Single-slot distinguisher for color `c : Fin P`: samples the `c`-th hybrid query tuple via
`Game.hybridFamily`, replaces coordinate `c` with the challenge query `q`, and invokes `D`. -/
def slotDistinguisher (S : PartitionedCPIR P ι β) (idx₀ idx₁ : (c : Fin P) → ι c)
    (D : ((c : Fin P) → List Bool) → Experiment) (n : ℕ) (c : Fin P) (q : List Bool) :
    Experiment :=
  Game.piSlotDistinguisher
    (fun j => (S.proto j).serverQuery n (idx₀ j))
    (fun j => (S.proto j).serverQuery n (idx₁ j)) D c q

/-- Concrete `P`-fold parallel hybrid bound: the distinguishing advantage between batch server
queries for `idx₀` and `idx₁` is bounded by the sum of the `P` single-slot advantages via
`slotDistinguisher`. -/
theorem partitionedCPIR_parallel_advantage_le_sum (S : PartitionedCPIR P ι β)
    (idx₀ idx₁ : (c : Fin P) → ι c) (n : ℕ) (D : ((c : Fin P) → List Bool) → Experiment) :
    Game.advantage (ProbComp.eval (batchServerQuery S n idx₀ >>= D))
        (ProbComp.eval (batchServerQuery S n idx₁ >>= D)) ≤
      ∑ c : Fin P,
        Game.advantage
          (ProbComp.eval ((S.proto c).serverQuery n (idx₀ c) >>=
            slotDistinguisher S idx₀ idx₁ D n c))
          (ProbComp.eval ((S.proto c).serverQuery n (idx₁ c) >>=
            slotDistinguisher S idx₀ idx₁ D n c)) := by
  simpa only [ProbComp.eval_bind, eval_batchServerQuery, slotDistinguisher] using
    Game.advantage_pi_le_sum (fun j => (S.proto j).serverQuery n (idx₀ j))
      (fun j => (S.proto j).serverQuery n (idx₁ j)) D

/-- Uniform strict-PPT efficiency certificate for `slotDistinguisher` composed with a framed word
distinguisher `D`. -/
theorem isPPT_slotDistinguisher (S : PartitionedCPIR P ι β) (idx₀ idx₁ : (c : Fin P) → ι c)
    (D : Distinguisher) (hD : IsPPT encBool D) (c : Fin P)
    (hppt₀ : ∀ j, IsPPTOn encUnary encBits (fun n => (S.proto j).serverQuery n (idx₀ j)))
    (hppt₁ : ∀ j, IsPPTOn encUnary encBits (fun n => (S.proto j).serverQuery n (idx₁ j))) :
    IsPPT encBool fun n q =>
      slotDistinguisher S idx₀ idx₁ (fun qs => D n (encFinFn P encBits qs)) n c q := by
  have hreal : ∀ j, IsPPTOn (encProd encUnary encBits) encBits
      (fun p => (S.proto j).serverQuery p.1 (idx₀ j)) :=
    fun j => (hppt₀ j).preprocess (by realize_ppt)
  have hideal : ∀ j, IsPPTOn (encProd encUnary encBits) encBits
      (fun p => (S.proto j).serverQuery p.1 (idx₁ j)) :=
    fun j => (hppt₁ j).preprocess (by realize_ppt)
  have henc : ComputableInPolyTime (encFinFn P encBits) (encFinFn P encBits) encBits :=
    .of_eq fun _ => rfl
  have hD' : IsPPTOn (encProd (encProd encUnary encBits) (encFinFn P encBits)) encBool
      (fun p => D p.1.1 (encFinFn P encBits p.2)) :=
    hD.on.preprocess (ComputableInPolyTime.pair (by realize_ppt) (henc.comp (by realize_ppt)))
  exact Game.isPPTOn_piSlotDistinguisher hreal hideal hD' (by realize_ppt) c

/-- If every per-color server query sampler `fun n => (S.proto c).serverQuery n (idx c)` is uniform
strict-PPT, then the framed parallel query sampler `batchServerQueryWord S · idx` is uniform
strict-PPT. -/
theorem isPPTOn_batchServerQueryWord (S : PartitionedCPIR P ι β) (idx : (c : Fin P) → ι c)
    (hppt : ∀ c, IsPPTOn encUnary encBits (fun n => (S.proto c).serverQuery n (idx c))) :
    IsPPTOn encUnary encBits (fun n => batchServerQueryWord S n idx) := by
  refine (isPPTOn_iff_encoded.mp (IsPPTOn.pi hppt)).congr fun n => ?_
  simp only [batchServerQueryWord, ProbComp.eval_map, eval_batchServerQuery]

/-- Asymptotic uniform strict-PPT parallel privacy: if every per-color protocol is `IsCompPrivate`
and the per-color query samplers for `idx₀` and `idx₁` are uniform strict-PPT, then the framed
batch server query ensembles for `idx₀` and `idx₁` are `ComputationallyIndistinguishable`. -/
theorem isCompPrivate_partitionedCPIR (S : PartitionedCPIR P ι β)
    (hpriv : ∀ c, (S.proto c).IsCompPrivate) (idx₀ idx₁ : (c : Fin P) → ι c)
    (hppt₀ : ∀ c, IsPPTOn encUnary encBits (fun n => (S.proto c).serverQuery n (idx₀ c)))
    (hppt₁ : ∀ c, IsPPTOn encUnary encBits (fun n => (S.proto c).serverQuery n (idx₁ c))) :
    ComputationallyIndistinguishable
      (fun n => ProbComp.eval (batchServerQueryWord S n idx₀))
      (fun n => ProbComp.eval (batchServerQueryWord S n idx₁)) := by
  have h := ComputationallyIndistinguishable.piFin (fun c => hpriv c (idx₀ c) (idx₁ c)) hppt₀ hppt₁
  have heq : ∀ idx, (fun n => ProbComp.eval (batchServerQueryWord S n idx)) =
      fun n => (ProbComp.eval (OracleComp.pi fun j => (S.proto j).serverQuery n (idx j))).map
        (encFinFn P encBits) := fun idx => funext fun n => by
    simp only [batchServerQueryWord, ProbComp.eval_map, eval_batchServerQuery]
  rw [heq idx₀, heq idx₁]
  exact h

/-- `S.toSingleServerCPIR` is `IsCompPrivate` whenever every per-color protocol is `IsCompPrivate`
and has uniform strict-PPT server query sampling for every index. -/
theorem isCompPrivate_toSingleServerCPIR (S : PartitionedCPIR P ι β)
    (hpriv : ∀ c, (S.proto c).IsCompPrivate)
    (hppt : ∀ c i, IsPPTOn encUnary encBits (fun n => (S.proto c).serverQuery n i)) :
    S.toSingleServerCPIR.IsCompPrivate := fun idx₀ idx₁ => by
  have h := isCompPrivate_partitionedCPIR S hpriv idx₀ idx₁
    (fun c => hppt c (idx₀ c)) (fun c => hppt c (idx₁ c))
  simpa only [eval_serverQuery_toSingleServerCPIR] using h

end Layer2

end Cslib.Crypto.Protocols.PIR.Computational
