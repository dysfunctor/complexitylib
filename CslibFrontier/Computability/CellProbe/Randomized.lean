/-
Copyright (c) 2026 Renfei Zhou, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.CellProbe.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Computability.RandomizedCost
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Randomized Cell-Probe Trees, Schemes, and Zero-Error Yao Averaging

This file extends `Cslib.CellProbe` ([Miltersen1999]) with internal-coin randomized cell-probe trees
(`RandProbeTree S w α := ProbOracleComp (@ProbeOp.Result S w) α`), randomized cell-probe schemes
(`Randomized.Scheme`), and the averaging (coin-fixing) argument, the easy direction of Yao's
principle [Yao1977], for zero-error (Las Vegas) randomized schemes.

Private coin draws (`unifSpec`) incur `0` cell probes, while each cell read or write incurs `1`
probe; in `Randomized.Scheme`, `init : PMF (Mem cells w)` is an uncharged initial-memory
distribution (which operations can inspect only by probing cells). Because every `ProbeOp.Result q`
is finite (`BitVec w` or `PUnit`), `ProbOracleComp.coinLaw` and `ProbOracleComp.fixCoins`
represent any `RandProbeTree` as a finite mixture of deterministic `ProbeTree`s
(`RandProbeTree.run_eq_coinLaw_bind_fixCoins`).

Averaging over coin-fixed deterministic schemes via
`Cslib.RandomizedCost.exists_mem_support_of_coinFixing` and
`Cslib.RandomizedCost.exists_mem_support_tsum_mul_le_of_coinFixing` (the easy direction of Yao's
principle [Yao1977]) converts any **zero-error (Las Vegas)** randomized scheme `P` (`hcorr` requires
every supported transcript on `correctSeqs` to satisfy `Good`, so bounded-error Monte Carlo schemes
and adaptive sequence adversaries are out of scope) into a deterministic scheme preserving
correctness across `correctSeqs` while incurring at most `P`'s expected probes under a fixed
oblivious sequence distribution `hardDist`:
* `exists_det_indexedScheme_le_expectedSeqProbes` fixes independent per-step coins and therefore
  returns an `IndexedScheme` (the **time-aware relaxation** of the cell-probe model whose `step`
  receives the global step index `t : ℕ` as a free clock outside cell memory); deterministic lower
  bounds paired with it must hold against step-indexed `IndexedScheme`s.
* `exists_det_scheme_le_expectedSeqProbes` is the random-initial-memory / coin-free-step
  specialization (`IsCoinFree`), returning a time-invariant `CellProbe.Scheme` without needing
  `opsAlphabet` or `horizon`.

## Main definitions

* `Cslib.CellProbe.RandProbeTree`, `Cslib.CellProbe.RandProbeTree.read`,
  `Cslib.CellProbe.RandProbeTree.write`, `Cslib.CellProbe.RandProbeTree.sample`,
  `Cslib.CellProbe.RandProbeTree.ofProbeTree`, `Cslib.CellProbe.RandProbeTree.run`,
  `Cslib.CellProbe.RandProbeTree.expectedProbes`, `Cslib.CellProbe.RandProbeTree.IsCoinFree`,
  `Cslib.CellProbe.RandProbeTree.toProbeTree`, `Cslib.CellProbe.RandProbeTree.padCells`:
  adaptive cell-probe trees with private finite-uniform coins, joint `(output, postMem, probes)`
  semantics, `ℝ≥0∞` expected probes, coin-free projection, and cell padding.
* `Cslib.CellProbe.Randomized.Scheme`, `Cslib.CellProbe.Randomized.Scheme.ofDeterministic`,
  `Cslib.CellProbe.Randomized.Scheme.runFrom`, `Cslib.CellProbe.Randomized.Scheme.runSeq`,
  `Cslib.CellProbe.Randomized.Scheme.expectedProbesFrom`,
  `Cslib.CellProbe.Randomized.Scheme.expectedSeqProbes`,
  `Cslib.CellProbe.Randomized.Scheme.expectedStepProbes`,
  `Cslib.CellProbe.Randomized.Scheme.padCells`: randomized cell-probe schemes with initial memory
  distribution `init : PMF (Mem cells w)` and per-operation `RandProbeTree`s.
* `Cslib.CellProbe.IndexedScheme.pullback`, `Cslib.CellProbe.Scheme.pullback`,
  `Cslib.CellProbe.Randomized.Scheme.pullback`: operation-homomorphism pullbacks across equivalent
  result families.
* `Cslib.CellProbe.Randomized.Scheme.fixIndexedScheme`,
  `Cslib.CellProbe.Randomized.Scheme.indexedSchemeLaw`,
  `Cslib.CellProbe.Randomized.Scheme.schemeLaw`: coin-fixed deterministic scheme laws over a finite
  `horizon` and finite operation alphabet `opsAlphabet : Finset Op` (or coin-free steps).

## Main results

* `Cslib.CellProbe.RandProbeTree.run_eq_coinLaw_bind_fixCoins`,
  `Cslib.CellProbe.RandProbeTree.expectedProbes_eq_coinLaw_tsum`: fixing private coins of a
  `RandProbeTree` reproduces its exact joint `(output, postMem, probes)` law and expected probes.
* `Cslib.CellProbe.Randomized.Scheme.runFrom_cons_fst`,
  `Cslib.CellProbe.Randomized.Scheme.runFrom_append_fst`,
  `Cslib.CellProbe.Randomized.Scheme.expectedProbesFrom_cons`,
  `Cslib.CellProbe.Randomized.Scheme.expectedProbesFrom_append`,
  `Cslib.CellProbe.Randomized.Scheme.expectedSeqProbes_append_singleton`:
  structural decomposition of `Randomized.Scheme.runFrom`, `expectedProbesFrom`, and
  `expectedSeqProbes`.
* `Cslib.CellProbe.Randomized.Scheme.runSeq_eq_indexedSchemeLaw_bind`,
  `Cslib.CellProbe.Randomized.Scheme.expectedSeqProbes_eq_indexedSchemeLaw_tsum`: multi-step
  coin-fixing equivalence over `Fin horizon × ↥opsAlphabet`.
* `Cslib.CellProbe.Randomized.Scheme.exists_det_indexedScheme_le_expectedSeqProbes`,
  `Cslib.CellProbe.Randomized.Scheme.exists_det_indexedScheme_tsum_mul_le`,
  `Cslib.CellProbe.Randomized.Scheme.exists_det_indexedScheme_le_expectedSeqProbes_of_fintype`:
  averaging (coin-fixing) argument, the easy direction of Yao's principle [Yao1977], for zero-error
  schemes against oblivious operation sequences, producing a step-indexed `IndexedScheme` in the
  coin-law support satisfying `Good ops (D_det.runSeq ops).1` for all `ops ∈ correctSeqs` and
  incurring at most `P`'s expected probes over `hardDist`.
* `Cslib.CellProbe.Randomized.Scheme.exists_det_scheme_le_expectedSeqProbes`:
  random-initial-memory / coin-free-step specialization producing a time-invariant deterministic
  `CellProbe.Scheme` without needing `opsAlphabet` or `horizon` (where randomness lives only in
  `init` and operations observe it only by probing cells).

## References

* [A. C.-C. Yao, *Probabilistic Computations: Toward a Unified Measure of Complexity*][Yao1977]
* [P. B. Miltersen, *Cell Probe Complexity — a Survey*][Miltersen1999]
-/

public section

namespace Cslib.CellProbe

open scoped ENNReal

universe u

/-! ### Query-budget characterization for `ProbeTree` -/

/-- Structural `depth` characterizes `OracleComp.IsQueryBounded` on `ProbeTree`. -/
theorem ProbeTree.isQueryBounded_iff_depth_le {S w : ℕ} {α : Type} (t : ProbeTree S w α) {n : ℕ} :
    t.IsQueryBounded n ↔ t.depth ≤ n := by
  induction t generalizing n with
  | pure a => exact ⟨fun _ => Nat.zero_le n, fun _ => .pure a n⟩
  | liftBind q cont ih =>
    change OracleComp.IsCostBounded (fun _ => 1) (PFunctor.FreeM.liftBind q cont) n ↔ _
    rw [OracleComp.IsCostBounded.liftBind_iff]
    cases q with
    | read i =>
      change (1 ≤ n ∧ ∀ v, OracleComp.IsQueryBounded (cont v) (n - 1)) ↔
        Finset.univ.sup (fun v => depth (cont v)) + 1 ≤ n
      simp only [ih]
      constructor
      · rintro ⟨hn, hcont⟩
        rw [← Nat.le_sub_iff_add_le hn]
        exact Finset.sup_le fun v _ => hcont v
      · intro hsup
        refine ⟨by omega, fun v => ?_⟩
        have hv : depth (cont v) ≤ Finset.univ.sup (fun v => depth (cont v)) :=
          Finset.le_sup (f := fun v => depth (cont v)) (Finset.mem_univ v)
        exact hv.trans (Nat.le_sub_of_add_le hsup)
    | write i v =>
      change (1 ≤ n ∧ ∀ u : PUnit, OracleComp.IsQueryBounded (cont u) (n - 1)) ↔
        depth (cont PUnit.unit) + 1 ≤ n
      simp only [ih]
      constructor
      · rintro ⟨hn, hcont⟩
        have hu := hcont PUnit.unit
        omega
      · intro hle
        exact ⟨by omega, fun u => by cases u; omega⟩

/-! ### Internal-coin randomized cell-probe trees -/

/-- Adaptive cell-probe tree on `S` cells of `w`-bit words with private finite-uniform coin draws
(`unifSpec`), defined as `ProbOracleComp (@ProbeOp.Result S w) α`. -/
abbrev RandProbeTree (S w : ℕ) (α : Type) : Type :=
  ProbOracleComp (@ProbeOp.Result S w) α

namespace RandProbeTree

variable {S S' w : ℕ} {α β : Type}

/-- Read cell `i : Fin S` (`1` probe). -/
@[expose] def read (i : Fin S) : RandProbeTree S w (BitVec w) :=
  ProbOracleComp.query (ProbeOp.read (w := w) i)

/-- Write `v : BitVec w` to cell `i : Fin S` (`1` probe). -/
@[expose] def write (i : Fin S) (v : BitVec w) : RandProbeTree S w PUnit :=
  ProbOracleComp.query (ProbeOp.write i v)

/-- Embed a closed `ProbComp` sampler (`0` probes). -/
@[expose] def sample (p : ProbComp α) : RandProbeTree S w α :=
  ProbOracleComp.sample p

/-- Embed a deterministic `ProbeTree` into `RandProbeTree` with zero coin draws. -/
@[expose] def ofProbeTree (t : ProbeTree S w α) : RandProbeTree S w α :=
  OracleComp.interpret ProbOracleComp.query t

/-- Joint distribution of `((result, postMem), probeCount)` executed from pre-memory `m`, charging
`0` probes for private coin samples (`.inl n`) and `1` probe per cell read/write (`.inr q`). -/
@[expose] noncomputable def run : RandProbeTree S w α → Mem S w → PMF ((α × Mem S w) × ℕ)
  | .pure a, m => PMF.pure ((a, m), 0)
  | .liftBind (.inl n) k, m =>
      (ProbComp.unifOracle n).bind fun c => run (k c) m
  | .liftBind (.inr (.read i)) k, m =>
      (run (k (m i)) m).map fun (out, p) => (out, p + 1)
  | .liftBind (.inr (.write i v)) k, m =>
      (run (k PUnit.unit) (Function.update m i v)).map fun (out, p) => (out, p + 1)

/-- Expected number of cell probes executed from pre-memory `m`, valued in `ℝ≥0∞`. -/
@[expose] noncomputable def expectedProbes (t : RandProbeTree S w α) (m : Mem S w) : ℝ≥0∞ :=
  ∑' z, (t.run m) z * (z.2 : ℝ≥0∞)

@[simp]
theorem run_pure (a : α) (m : Mem S w) :
    run (pure a : RandProbeTree S w α) m = PMF.pure ((a, m), 0) :=
  rfl

@[simp]
theorem run_read (i : Fin S) (m : Mem S w) :
    run (read i : RandProbeTree S w _) m = PMF.pure ((m i, m), 1) := by
  change (PMF.pure ((m i, m), 0)).map (fun (out, p) => (out, p + 1)) = _
  simp

@[simp]
theorem run_write (i : Fin S) (v : BitVec w) (m : Mem S w) :
    run (write i v) m = PMF.pure ((PUnit.unit, Function.update m i v), 1) := by
  change (PMF.pure ((PUnit.unit, Function.update m i v), 0)).map (fun (out, p) => (out, p + 1)) = _
  simp

@[simp]
theorem run_bind (t : RandProbeTree S w α) (k : α → RandProbeTree S w β) (m : Mem S w) :
    run (t >>= k) m =
      (t.run m).bind fun ((a, m'), p₁) =>
        ((k a).run m').map fun (out, p₂) => (out, p₁ + p₂) := by
  induction t generalizing m with
  | pure a =>
    change (k a).run m = (PMF.pure ((a, m), 0)).bind _
    rw [PMF.pure_bind]
    simp only [zero_add]
    exact (PMF.map_id _).symm
  | liftBind q cont ih =>
    rcases q with n | ⟨i⟩ | ⟨i, v⟩
    · change (ProbComp.unifOracle n).bind (fun c => run (cont c >>= k) m) =
        ((ProbComp.unifOracle n).bind fun c => run (cont c) m).bind _
      simp only [ih, PMF.bind_bind]
    · change (run (cont (m i) >>= k) m).map (fun (out, p) => (out, p + 1)) =
        ((run (cont (m i)) m).map (fun (out, p) => (out, p + 1))).bind _
      simp only [ih (m i) m, pmf_norm]
      refine congrArg (PMF.bind (run (cont (m i)) m)) (funext fun ((a, m'), p₁) =>
        congrArg (PMF.map · ((k a).run m')) (funext fun (_, _) => Prod.ext rfl (by omega)))
    · change (run (cont PUnit.unit >>= k) (Function.update m i v)).map
          (fun (out, p) => (out, p + 1)) =
        ((run (cont PUnit.unit) (Function.update m i v)).map
          (fun (out, p) => (out, p + 1))).bind _
      simp only [ih PUnit.unit (Function.update m i v), pmf_norm]
      refine congrArg (PMF.bind (run (cont PUnit.unit) (Function.update m i v)))
        (funext fun ((a, m'), p₁) =>
          congrArg (PMF.map · ((k a).run m')) (funext fun (_, _) => Prod.ext rfl (by omega)))

@[simp]
theorem run_map (f : α → β) (t : RandProbeTree S w α) (m : Mem S w) :
    run (f <$> t) m = (t.run m).map fun ((a, m'), p) => ((f a, m'), p) := by
  rw [← bind_pure_comp, run_bind, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind (t.run m)) (funext fun ((a, m'), p) => ?_)
  simp [PMF.pure_map]

@[simp]
theorem run_sample (p : ProbComp α) (m : Mem S w) :
    run (sample p : RandProbeTree S w α) m = (ProbComp.eval p).map fun a => ((a, m), 0) := by
  induction p with
  | pure a => simp [sample]
  | liftBind n cont ih =>
    change (ProbComp.unifOracle n).bind (fun c => run (sample (cont c)) m) =
      ((ProbComp.unifOracle n).bind fun c => ProbComp.eval (cont c)).map _
    simp only [ih, PMF.map_bind]

@[simp]
theorem run_ofProbeTree (t : ProbeTree S w α) (m : Mem S w) :
    (ofProbeTree t).run m = PMF.pure (t.run m, t.probes m) := by
  induction t generalizing m with
  | pure a => rfl
  | liftBind q cont ih =>
    cases q with
    | read i =>
      change ((ofProbeTree (cont (m i))).run m).map (fun (out, p) => (out, p + 1)) = _
      rw [ih (m i) m, PMF.pure_map]
      exact congrArg PMF.pure (Prod.ext rfl (Nat.add_comm _ 1))
    | write i v =>
      change ((ofProbeTree (cont PUnit.unit)).run (Function.update m i v)).map
        (fun (out, p) => (out, p + 1)) = _
      rw [ih PUnit.unit (Function.update m i v), PMF.pure_map]
      exact congrArg PMF.pure (Prod.ext rfl (Nat.add_comm _ 1))

@[simp]
theorem expectedProbes_pure (a : α) (m : Mem S w) :
    (pure a : RandProbeTree S w α).expectedProbes m = 0 := by
  simp [expectedProbes]

@[simp]
theorem expectedProbes_read (i : Fin S) (m : Mem S w) :
    (read i : RandProbeTree S w _).expectedProbes m = 1 := by
  rw [expectedProbes, run_read, Probability.PMF.tsum_pure_mul]
  simp

@[simp]
theorem expectedProbes_write (i : Fin S) (v : BitVec w) (m : Mem S w) :
    (write i v).expectedProbes m = 1 := by
  rw [expectedProbes, run_write, Probability.PMF.tsum_pure_mul]
  simp

@[simp]
theorem expectedProbes_sample (p : ProbComp α) (m : Mem S w) :
    (sample p : RandProbeTree S w α).expectedProbes m = 0 := by
  rw [expectedProbes, run_sample, Probability.PMF.tsum_map_mul]
  simp

@[simp]
theorem expectedProbes_ofProbeTree (t : ProbeTree S w α) (m : Mem S w) :
    (ofProbeTree t).expectedProbes m = (t.probes m : ℝ≥0∞) := by
  rw [expectedProbes, run_ofProbeTree, Probability.PMF.tsum_pure_mul]

@[simp]
theorem expectedProbes_map (f : α → β) (t : RandProbeTree S w α) (m : Mem S w) :
    (f <$> t).expectedProbes m = t.expectedProbes m := by
  rw [expectedProbes, run_map, Probability.PMF.tsum_map_mul]
  rfl

theorem expectedProbes_bind (t : RandProbeTree S w α) (k : α → RandProbeTree S w β)
    (m : Mem S w) :
    (t >>= k).expectedProbes m =
      t.expectedProbes m +
        ∑' am : α × Mem S w,
          ((t.run m).map Prod.fst) am * (k am.1).expectedProbes am.2 := by
  rw [expectedProbes, run_bind, Probability.PMF.tsum_bind_mul, Probability.PMF.tsum_map_mul]
  have hterm : ∀ z : (α × Mem S w) × ℕ,
      (t.run m) z *
        (∑' z₂ : (β × Mem S w) × ℕ,
          (((k z.1.1).run z.1.2).map (fun (out, p₂) => (out, z.2 + p₂))) z₂ * (z₂.2 : ℝ≥0∞)) =
      (t.run m) z * (z.2 : ℝ≥0∞) +
        (t.run m) z * (k z.1.1).expectedProbes z.1.2 := by
    rintro ⟨⟨a, m'⟩, p₁⟩
    rw [Probability.PMF.tsum_map_mul]
    simp only [Nat.cast_add, mul_add, tsum_add, ENNReal.tsum_mul_right,
      ((k a).run m').tsum_coe, one_mul, expectedProbes]
  simp only [hterm, tsum_add]
  rfl

/-! ### Coin-fixing, coin-free projection, and cell padding for `RandProbeTree` -/

/-- Fixing private coins `ω ← ProbOracleComp.coinLaw t` reproduces the exact joint
`((result, postMem), probes)` distribution of `t.run m`. -/
theorem run_eq_coinLaw_bind_fixCoins (t : RandProbeTree S w α) (m : Mem S w) :
    t.run m = (ProbOracleComp.coinLaw t).bind fun ω =>
      PMF.pure
        (ProbeTree.run (ProbOracleComp.fixCoins t ω) m,
         ProbeTree.probes (ProbOracleComp.fixCoins t ω) m) := by
  induction t generalizing m with
  | pure a =>
    have hpure : ProbOracleComp.coinLaw (.pure a : RandProbeTree S w α) = PMF.pure PUnit.unit :=
      ProbOracleComp.coinLaw_pure a
    dsimp only [ProbOracleComp.Coins, ProbOracleComp.fixCoins] at hpure ⊢
    rw [hpure]
    simp
  | liftBind q cont ih =>
    rcases q with n | ⟨i⟩ | ⟨i, v⟩
    · dsimp only [ProbOracleComp.Coins, ProbOracleComp.fixCoins]
      rw [ProbOracleComp.coinLaw_liftBind_inl]
      change (ProbComp.unifOracle n).bind (fun c => run (cont c) m) = _
      simp only [pmf_norm]
      exact congrArg (PMF.bind (ProbComp.unifOracle n)) (funext fun c => ih c m)
    · dsimp only [ProbOracleComp.Coins, ProbOracleComp.fixCoins]
      rw [ProbOracleComp.coinLaw_liftBind_inr]
      change (run (cont (m i)) m).map (fun (out, p) => (out, p + 1)) = _
      rw [ih (m i) m, PMF.map_bind,
        ← Probability.PMF.pi_map_eval (fun y => ProbOracleComp.coinLaw (cont y)) (m i),
        PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun f => ?_)
      simp only [Function.comp_apply, PMF.pure_map]
      exact congrArg PMF.pure (Prod.ext rfl (Nat.add_comm _ 1))
    · dsimp only [ProbOracleComp.Coins, ProbOracleComp.fixCoins]
      rw [ProbOracleComp.coinLaw_liftBind_inr]
      change (run (cont PUnit.unit) (Function.update m i v)).map
        (fun (out, p) => (out, p + 1)) = _
      rw [ih PUnit.unit _, PMF.map_bind,
        ← Probability.PMF.pi_map_eval (fun y => ProbOracleComp.coinLaw (cont y)) PUnit.unit,
        PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun f => ?_)
      simp only [Function.comp_apply, PMF.pure_map]
      exact congrArg PMF.pure (Prod.ext rfl (Nat.add_comm _ 1))

/-- Expected probe count of `t` from `m` equals the `coinLaw t`-average of
`ProbeTree.probes (fixCoins t ω) m`. -/
theorem expectedProbes_eq_coinLaw_tsum (t : RandProbeTree S w α) (m : Mem S w) :
    t.expectedProbes m =
      ∑' ω, ProbOracleComp.coinLaw t ω *
        (ProbeTree.probes (ProbOracleComp.fixCoins t ω) m : ℝ≥0∞) :=
  RandomizedCost.tsum_snd_eq_of_bind_pure (ProbOracleComp.coinLaw t)
    (fun ω => ProbeTree.run (ProbOracleComp.fixCoins t ω) m)
    (fun ω => ProbeTree.probes (ProbOracleComp.fixCoins t ω) m)
    (t.run_eq_coinLaw_bind_fixCoins m)

/-- Predicate that a `RandProbeTree` makes no private coin draws (`Sum.inl`). -/
@[expose] def IsCoinFree : RandProbeTree S w α → Prop
  | .pure _ => True
  | .liftBind (.inl _) _ => False
  | .liftBind (.inr _) k => ∀ y, IsCoinFree (k y)

/-- Project a coin-free `RandProbeTree` to a deterministic `ProbeTree`. -/
@[expose] def toProbeTree : (t : RandProbeTree S w α) → t.IsCoinFree → ProbeTree S w α
  | .pure a, _ => .pure a
  | .liftBind (.inl _) _, h => False.elim h
  | .liftBind (.inr q) k, h => .liftBind q fun y => toProbeTree (k y) (h y)

@[simp]
theorem isCoinFree_pure (a : α) : (pure a : RandProbeTree S w α).IsCoinFree :=
  trivial

@[simp]
theorem isCoinFree_read (i : Fin S) : (read i : RandProbeTree S w _).IsCoinFree :=
  fun _ => trivial

@[simp]
theorem isCoinFree_write (i : Fin S) (v : BitVec w) : (write i v).IsCoinFree :=
  fun _ => trivial

@[simp]
theorem isCoinFree_ofProbeTree (t : ProbeTree S w α) : (ofProbeTree t).IsCoinFree := by
  induction t with
  | pure _ => trivial
  | liftBind _ _ ih => exact ih

@[simp]
theorem toProbeTree_ofProbeTree (t : ProbeTree S w α) :
    toProbeTree (ofProbeTree t) (isCoinFree_ofProbeTree t) = t := by
  induction t with
  | pure _ => rfl
  | liftBind q cont ih =>
    change PFunctor.FreeM.liftBind q
      (fun y => toProbeTree (ofProbeTree (cont y)) (isCoinFree_ofProbeTree (cont y))) = _
    exact congrArg (PFunctor.FreeM.liftBind q) (funext ih)

theorem run_eq_pure_of_isCoinFree (t : RandProbeTree S w α) (ht : t.IsCoinFree) (m : Mem S w) :
    t.run m = PMF.pure ((toProbeTree t ht).run m, (toProbeTree t ht).probes m) := by
  induction t generalizing m with
  | pure a => rfl
  | liftBind q cont ih =>
    rcases q with n | ⟨i⟩ | ⟨i, v⟩
    · exact False.elim ht
    · change (run (cont (m i)) m).map (fun (out, p) => (out, p + 1)) = _
      rw [ih (m i) (ht (m i)) m, PMF.pure_map]
      exact congrArg PMF.pure (Prod.ext rfl (Nat.add_comm _ 1))
    · change (run (cont PUnit.unit) (Function.update m i v)).map (fun (out, p) => (out, p + 1)) = _
      rw [ih PUnit.unit (ht PUnit.unit) (Function.update m i v), PMF.pure_map]
      exact congrArg PMF.pure (Prod.ext rfl (Nat.add_comm _ 1))

theorem expectedProbes_eq_of_isCoinFree (t : RandProbeTree S w α) (ht : t.IsCoinFree)
    (m : Mem S w) :
    t.expectedProbes m = ((toProbeTree t ht).probes m : ℝ≥0∞) := by
  rw [expectedProbes, run_eq_pure_of_isCoinFree t ht m, Probability.PMF.tsum_pure_mul]

/-- Lift a `RandProbeTree S w α` to `S'` cells (`S ≤ S'`) via `Fin.castLE`. -/
@[expose] def padCells (h : S ≤ S') : RandProbeTree S w α → RandProbeTree S' w α
  | .pure a => .pure a
  | .liftBind (.inl n) k => .liftBind (.inl n) fun c => padCells h (k c)
  | .liftBind (.inr (.read i)) k =>
      .liftBind (.inr (.read (Fin.castLE h i))) fun v => padCells h (k v)
  | .liftBind (.inr (.write i v)) k =>
      .liftBind (.inr (.write (Fin.castLE h i) v)) fun u => padCells h (k u)

theorem run_padCells (h : S ≤ S') (t : RandProbeTree S w α) (m : Mem S w) :
    (t.padCells h).run (padMem m) =
      (t.run m).map fun ((a, m₁), p) => ((a, padMem m₁), p) := by
  induction t generalizing m with
  | pure a => simp [padCells]
  | liftBind q cont ih =>
    rcases q with n | ⟨i⟩ | ⟨i, v⟩
    · change (ProbComp.unifOracle n).bind (fun c => run (padCells h (cont c)) (padMem m)) =
        ((ProbComp.unifOracle n).bind fun c => run (cont c) m).map _
      simp only [ih, PMF.map_bind]
    · change (run (padCells h (cont (padMem m (Fin.castLE h i)))) (padMem m)).map
          (fun (out, p) => (out, p + 1)) =
        ((run (cont (m i)) m).map (fun (out, p) => (out, p + 1))).map _
      rw [padMem_castLE, ih (m i) m, PMF.map_comp, PMF.map_comp]
      rfl
    · change (run (padCells h (cont PUnit.unit))
          (Function.update (padMem m) (Fin.castLE h i) v)).map (fun (out, p) => (out, p + 1)) =
        ((run (cont PUnit.unit) (Function.update m i v)).map (fun (out, p) => (out, p + 1))).map _
      rw [padMem_update, ih PUnit.unit (Function.update m i v), PMF.map_comp, PMF.map_comp]
      rfl

@[simp]
theorem expectedProbes_padCells (h : S ≤ S') (t : RandProbeTree S w α) (m : Mem S w) :
    (t.padCells h).expectedProbes (padMem m) = t.expectedProbes m := by
  rw [expectedProbes, run_padCells, Probability.PMF.tsum_map_mul]
  rfl

end RandProbeTree

/-! ### Randomized cell-probe schemes and Yao averaging for zero-error schemes -/

namespace Randomized

/-- Randomized cell-probe scheme with `cells` cells of `w`-bit words, consisting of an initial
memory distribution `init : PMF (Mem cells w)` (`0` probes) and per-operation internal-coin probe
trees `step : (o : Op) → RandProbeTree cells w (Result o)`. -/
structure Scheme (Op : Type u) (Result : Op → Type) (cells w : ℕ) where
  /-- Initial cell memory distribution (`0` probes; persistent state lives in `cells` words). -/
  init : PMF (Mem cells w)
  /-- Adaptive randomized cell-probe decision tree executed for each operation `o : Op`. -/
  step : (o : Op) → RandProbeTree cells w (Result o)

namespace Scheme

variable {Op : Type u} {Result : Op → Type} {cells cells' w : ℕ}

/-- Embed a deterministic `CellProbe.Scheme` as a `Randomized.Scheme`. -/
@[expose] noncomputable def ofDeterministic (D : CellProbe.Scheme Op Result cells w) :
    Scheme Op Result cells w where
  init := PMF.pure D.init
  step o := RandProbeTree.ofProbeTree (D.step o)

/-- Joint distribution of `((transcript, postMem), probeCount)` executed across `ops` starting from
pre-memory `m`. -/
@[expose] noncomputable def runFrom (P : Scheme Op Result cells w) :
    Mem cells w → List Op → PMF ((List (Sigma Result) × Mem cells w) × ℕ)
  | m, [] => PMF.pure (([], m), 0)
  | m, o :: ops =>
      ((P.step o).run m).bind fun ((a, m'), p₁) =>
        (P.runFrom m' ops).map fun ((tr, m''), p₂) => ((⟨o, a⟩ :: tr, m''), p₁ + p₂)

/-- Joint distribution of `(transcript, totalProbes)` across `ops` starting from `P.init`. -/
@[expose] noncomputable def runSeq (P : Scheme Op Result cells w) (ops : List Op) :
    PMF (List (Sigma Result) × ℕ) :=
  P.init.bind fun m₀ => (P.runFrom m₀ ops).map fun ((tr, _), p) => (tr, p)

/-- Expected total cell probes across `ops` starting from pre-memory `m`, valued in `ℝ≥0∞`. -/
@[expose] noncomputable def expectedProbesFrom (P : Scheme Op Result cells w) (m : Mem cells w)
    (ops : List Op) : ℝ≥0∞ :=
  ∑' z, (P.runFrom m ops) z * (z.2 : ℝ≥0∞)

/-- Expected total cell probes across `ops` starting from `P.init`, valued in `ℝ≥0∞`. -/
@[expose] noncomputable def expectedSeqProbes (P : Scheme Op Result cells w) (ops : List Op) :
    ℝ≥0∞ :=
  ∑' z, (P.runSeq ops) z * (z.2 : ℝ≥0∞)

@[simp]
theorem runFrom_nil (P : Scheme Op Result cells w) (m : Mem cells w) :
    P.runFrom m [] = PMF.pure (([], m), 0) :=
  rfl

@[simp]
theorem runFrom_cons (P : Scheme Op Result cells w) (m : Mem cells w) (o : Op) (ops : List Op) :
    P.runFrom m (o :: ops) =
      ((P.step o).run m).bind fun ((a, m'), p₁) =>
        (P.runFrom m' ops).map fun ((tr, m''), p₂) => ((⟨o, a⟩ :: tr, m''), p₁ + p₂) :=
  rfl

@[simp]
theorem runSeq_nil (P : Scheme Op Result cells w) :
    P.runSeq [] = PMF.pure ([], 0) := by
  simp [runSeq]

@[simp]
theorem expectedSeqProbes_nil (P : Scheme Op Result cells w) :
    P.expectedSeqProbes [] = 0 := by
  simp [expectedSeqProbes]

theorem expectedSeqProbes_eq_init_tsum (P : Scheme Op Result cells w) (ops : List Op) :
    P.expectedSeqProbes ops = ∑' m₀, P.init m₀ * P.expectedProbesFrom m₀ ops := by
  rw [expectedSeqProbes, runSeq, Probability.PMF.tsum_bind_mul]
  refine tsum_congr fun m₀ => congrArg (P.init m₀ * ·) ?_
  rw [Probability.PMF.tsum_map_mul]
  refine tsum_congr fun ((_, _), _) => rfl

/-- Expected cell probes of executing single operation `o` after running `ops` from `P.init`,
averaged over `P.init` and all internal coins of `ops` and `o`. -/
@[expose] noncomputable def expectedStepProbes (P : Scheme Op Result cells w)
    (ops : List Op) (o : Op) : ℝ≥0∞ :=
  ∑' tm : List (Sigma Result) × Mem cells w,
    (P.init.bind fun m₀ => (P.runFrom m₀ ops).map Prod.fst) tm *
      (P.step o).expectedProbes tm.2

/-- First-component `(transcript, postMem)` decomposition of `Randomized.Scheme.runFrom` on
`o :: ops`. -/
theorem runFrom_cons_fst (P : Scheme Op Result cells w) (m : Mem cells w)
    (o : Op) (ops : List Op) :
    (P.runFrom m (o :: ops)).map Prod.fst =
      (((P.step o).run m).map Prod.fst).bind fun (a, m') =>
        ((P.runFrom m' ops).map Prod.fst).map fun (tr, m'') => (⟨o, a⟩ :: tr, m'') := by
  simp only [runFrom_cons, pmf_norm]

/-- First-component `(transcript, postMem)` decomposition of `Randomized.Scheme.runFrom` across
`ops₁ ++ ops₂`. -/
theorem runFrom_append_fst (P : Scheme Op Result cells w) (m : Mem cells w)
    (ops₁ ops₂ : List Op) :
    (P.runFrom m (ops₁ ++ ops₂)).map Prod.fst =
      ((P.runFrom m ops₁).map Prod.fst).bind fun (tr₁, m₁) =>
        ((P.runFrom m₁ ops₂).map Prod.fst).map fun (tr₂, m₂) => (tr₁ ++ tr₂, m₂) := by
  induction ops₁ generalizing m with
  | nil =>
    simp only [List.nil_append, runFrom_nil, pmf_norm]
  | cons o rest ih =>
    simp only [List.cons_append, P.runFrom_cons_fst, ih, pmf_norm]

/-- Stepwise expected-probe recurrence for `Randomized.Scheme.expectedProbesFrom` on `o :: ops`. -/
theorem expectedProbesFrom_cons (P : Scheme Op Result cells w) (m : Mem cells w)
    (o : Op) (ops : List Op) :
    P.expectedProbesFrom m (o :: ops) =
      (P.step o).expectedProbes m +
        ∑' am : Result o × Mem cells w,
          (((P.step o).run m).map Prod.fst) am * P.expectedProbesFrom am.2 ops := by
  rw [expectedProbesFrom, runFrom_cons, Probability.PMF.tsum_bind_mul,
    Probability.PMF.tsum_map_mul]
  have hterm : ∀ z : (Result o × Mem cells w) × ℕ,
      ((P.step o).run m) z *
        (∑' z₂ : (List (Sigma Result) × Mem cells w) × ℕ,
          ((P.runFrom z.1.2 ops).map (fun ((tr, m''), p₂) =>
            ((⟨o, z.1.1⟩ :: tr, m''), z.2 + p₂))) z₂ * (z₂.2 : ℝ≥0∞)) =
      ((P.step o).run m) z * (z.2 : ℝ≥0∞) +
        ((P.step o).run m) z * P.expectedProbesFrom z.1.2 ops := fun ⟨⟨_, m'⟩, _⟩ => by
    simp only [Probability.PMF.tsum_map_mul, Nat.cast_add, mul_add, tsum_add,
      ENNReal.tsum_mul_right, (P.runFrom m' ops).tsum_coe, one_mul, expectedProbesFrom]
  simp only [hterm, tsum_add]
  rfl

/-- Append decomposition for `Randomized.Scheme.expectedProbesFrom` across `ops₁ ++ ops₂`. -/
theorem expectedProbesFrom_append (P : Scheme Op Result cells w) (m : Mem cells w)
    (ops₁ ops₂ : List Op) :
    P.expectedProbesFrom m (ops₁ ++ ops₂) =
      P.expectedProbesFrom m ops₁ +
        ∑' tm : List (Sigma Result) × Mem cells w,
          ((P.runFrom m ops₁).map Prod.fst) tm * P.expectedProbesFrom tm.2 ops₂ := by
  induction ops₁ generalizing m with
  | nil =>
    simp only [List.nil_append, expectedProbesFrom, runFrom_nil, Probability.PMF.tsum_pure_mul,
      Nat.cast_zero, zero_add, PMF.pure_map]
  | cons o rest ih =>
    have hpull :
        (∑' am : Result o × Mem cells w,
          (((P.step o).run m).map Prod.fst) am * P.expectedProbesFrom am.2 (rest ++ ops₂)) =
        (∑' am : Result o × Mem cells w,
          (((P.step o).run m).map Prod.fst) am * P.expectedProbesFrom am.2 rest) +
        ∑' tm : List (Sigma Result) × Mem cells w,
          ((P.runFrom m (o :: rest)).map Prod.fst) tm * P.expectedProbesFrom tm.2 ops₂ := by
      rw [P.runFrom_cons_fst, Probability.PMF.tsum_bind_mul]
      simp only [ih, mul_add, tsum_add, Probability.PMF.tsum_map_mul]
    rw [List.cons_append, P.expectedProbesFrom_cons m o (rest ++ ops₂),
      P.expectedProbesFrom_cons m o rest, hpull, ← add_assoc]

/-- Appending a single operation `o` adds `P.expectedStepProbes ops o` to `P.expectedSeqProbes`. -/
theorem expectedSeqProbes_append_singleton (P : Scheme Op Result cells w)
    (ops : List Op) (o : Op) :
    P.expectedSeqProbes (ops ++ [o]) = P.expectedSeqProbes ops + P.expectedStepProbes ops o := by
  have hone (m₁ : Mem cells w) : P.expectedProbesFrom m₁ [o] = (P.step o).expectedProbes m₁ := by
    rw [P.expectedProbesFrom_cons]
    simp only [expectedProbesFrom, runFrom_nil, Probability.PMF.tsum_pure_mul, Nat.cast_zero,
      mul_zero, tsum_zero, add_zero]
  rw [P.expectedSeqProbes_eq_init_tsum (ops ++ [o]), P.expectedSeqProbes_eq_init_tsum ops]
  simp only [P.expectedProbesFrom_append, hone, mul_add, tsum_add]
  congr 1
  simp only [expectedStepProbes, Probability.PMF.tsum_bind_mul, Probability.PMF.tsum_map_mul]

/-- If `(P.step o).expectedProbes m ≤ B` for every memory `m`, then
`P.expectedStepProbes ops o ≤ B`. -/
theorem expectedStepProbes_le_of_forall (P : Scheme Op Result cells w)
    (ops : List Op) (o : Op) {B : ℝ≥0∞}
    (htq : ∀ m, (P.step o).expectedProbes m ≤ B) :
    P.expectedStepProbes ops o ≤ B :=
  Probability.PMF.tsum_mul_le_of_support _ fun tm _ => htq tm.2

/-- Expected sequence probes are monotone under appending operations. -/
theorem expectedSeqProbes_le_append (P : Scheme Op Result cells w) (ops₁ ops₂ : List Op) :
    P.expectedSeqProbes ops₁ ≤ P.expectedSeqProbes (ops₁ ++ ops₂) := by
  rw [P.expectedSeqProbes_eq_init_tsum ops₁, P.expectedSeqProbes_eq_init_tsum (ops₁ ++ ops₂)]
  refine tsum_le_tsum fun m₀ => ?_
  rw [P.expectedProbesFrom_append]
  exact mul_le_mul_right le_self_add _

/-- Pad a `Randomized.Scheme` from `cells` cells to `cells'` cells (`cells ≤ cells'`). -/
@[expose] noncomputable def padCells (h : cells ≤ cells') (P : Scheme Op Result cells w) :
    Scheme Op Result cells' w where
  init := P.init.map padMem
  step o := (P.step o).padCells h

@[simp]
theorem padCells_step (h : cells ≤ cells') (P : Scheme Op Result cells w) (o : Op) :
    (P.padCells h).step o = (P.step o).padCells h :=
  rfl

theorem runFrom_padCells (h : cells ≤ cells') (P : Scheme Op Result cells w) (m : Mem cells w)
    (ops : List Op) :
    (P.padCells h).runFrom (padMem m) ops =
      (P.runFrom m ops).map fun ((tr, m₁), p) => ((tr, padMem m₁), p) := by
  induction ops generalizing m with
  | nil => simp [runFrom]
  | cons o rest ih =>
    simp only [runFrom_cons, padCells_step, RandProbeTree.run_padCells, PMF.bind_map,
      PMF.map_bind]
    refine congrArg (PMF.bind ((P.step o).run m)) (funext fun ((a, m'), p₁) => ?_)
    simp only [Function.comp_def, ih m', PMF.map_comp]

@[simp]
theorem runSeq_padCells (h : cells ≤ cells') (P : Scheme Op Result cells w) (ops : List Op) :
    (P.padCells h).runSeq ops = P.runSeq ops := by
  simp only [runSeq, padCells, PMF.bind_map]
  refine congrArg (PMF.bind P.init) (funext fun m₀ => ?_)
  change ((P.padCells h).runFrom (padMem m₀) ops).map (fun ((tr, _), p) => (tr, p)) = _
  rw [runFrom_padCells, PMF.map_comp]
  rfl

@[simp]
theorem expectedSeqProbes_padCells (h : cells ≤ cells') (P : Scheme Op Result cells w)
    (ops : List Op) :
    (P.padCells h).expectedSeqProbes ops = P.expectedSeqProbes ops := by
  simp only [expectedSeqProbes, runSeq_padCells]

/-! #### Multi-step private-coin fixing over `Fin horizon × ↥opsAlphabet` -/

/-- Fix an initial memory `m₀` and an array `Ω` of step-and-operation-indexed private coin trees
over `Fin horizon × ↥opsAlphabet` into a deterministic `IndexedScheme` (returning `pure default`
outside `horizon` or outside `opsAlphabet`). -/
@[expose] def fixIndexedScheme [DecidableEq Op] [∀ o, Inhabited (Result o)]
    (P : Scheme Op Result cells w) (horizon : ℕ) (opsAlphabet : Finset Op)
    (m₀ : Mem cells w)
    (Ω : ∀ idx : Fin horizon × ↥opsAlphabet, ProbOracleComp.Coins (P.step idx.2.val)) :
    IndexedScheme Op Result cells w where
  init := m₀
  step t o :=
    if ht : t < horizon then
      if ho : o ∈ opsAlphabet then
        ProbOracleComp.fixCoins (P.step o) (Ω (⟨t, ht⟩, ⟨o, ho⟩))
      else
        pure default
    else
      pure default

/-- Product distribution over deterministic `IndexedScheme`s obtained by sampling `m₀ ← P.init`
and independent private coins `ProbOracleComp.coinLaw (P.step o)` for each `(t, o)` in
`Fin horizon × ↥opsAlphabet`. -/
@[expose] noncomputable def indexedSchemeLaw [DecidableEq Op] [∀ o, Inhabited (Result o)]
    (P : Scheme Op Result cells w) (horizon : ℕ) (opsAlphabet : Finset Op) :
    PMF (IndexedScheme Op Result cells w) :=
  P.init.bind fun m₀ =>
    (Probability.PMF.pi fun idx : Fin horizon × ↥opsAlphabet =>
      ProbOracleComp.coinLaw (P.step idx.2.val)).map
      (P.fixIndexedScheme horizon opsAlphabet m₀)

private theorem runFrom_eq_pi_bind_runInterval [DecidableEq Op] [∀ o, Inhabited (Result o)]
    (P : Scheme Op Result cells w) (horizon : ℕ) (opsAlphabet : Finset Op)
    (m₀ m : Mem cells w) (t₀ : ℕ) (ops : List Op)
    (p : ∀ idx : Fin horizon × ↥opsAlphabet, PMF (ProbOracleComp.Coins (P.step idx.2.val)))
    (hlen : t₀ + ops.length ≤ horizon)
    (halph : ∀ o ∈ ops, o ∈ opsAlphabet)
    (hfresh : ∀ (t : Fin horizon) (o : ↥opsAlphabet),
      t₀ ≤ t.val → p (t, o) = ProbOracleComp.coinLaw (P.step o.val)) :
    (Probability.PMF.pi p).bind (fun Ω =>
      let D := P.fixIndexedScheme horizon opsAlphabet m₀ Ω
      PMF.pure (D.runInterval t₀ m ops, D.probesInterval t₀ m ops)) =
      P.runFrom m ops := by
  induction ops generalizing t₀ m p with
  | nil =>
    simp [runFrom]
  | cons o rest ih =>
    simp only [List.length_cons] at hlen
    have ht₀ : t₀ < horizon := by omega
    have ho : o ∈ opsAlphabet := halph o List.mem_cons_self
    set idx₀ : Fin horizon × ↥opsAlphabet := (⟨t₀, ht₀⟩, ⟨o, ho⟩)
    rw [← Probability.PMF.pi_bind_update p idx₀, PMF.bind_bind]
    have hp₀ : p idx₀ = ProbOracleComp.coinLaw (P.step o) :=
      hfresh ⟨t₀, ht₀⟩ ⟨o, ho⟩ le_rfl
    rw [hp₀]
    have hstep : ∀ ω₀ : ProbOracleComp.Coins (P.step o),
        (Probability.PMF.pi (Function.update p idx₀ (PMF.pure ω₀))).bind (fun Ω =>
          let D := P.fixIndexedScheme horizon opsAlphabet m₀ Ω
          PMF.pure (D.runInterval t₀ m (o :: rest), D.probesInterval t₀ m (o :: rest))) =
        let d₀ : ProbeTree cells w (Result o) := ProbOracleComp.fixCoins (P.step o) ω₀
        (P.runFrom (d₀.run m).2 rest).map fun ((tr, m''), p₂) =>
          ((⟨o, (d₀.run m).1⟩ :: tr, m''), d₀.probes m + p₂) := by
      intro ω₀
      set p' := Function.update p idx₀ (PMF.pure ω₀)
      set d₀ : ProbeTree cells w (Result o) := ProbOracleComp.fixCoins (P.step o) ω₀
      set f₀ : (List (Sigma Result) × Mem cells w) × ℕ →
          (List (Sigma Result) × Mem cells w) × ℕ :=
        fun ((tr, m''), p₂) => ((⟨o, (d₀.run m).1⟩ :: tr, m''), d₀.probes m + p₂)
      have hcongr :
          (Probability.PMF.pi p').bind (fun Ω =>
            let D := P.fixIndexedScheme horizon opsAlphabet m₀ Ω
            PMF.pure (D.runInterval t₀ m (o :: rest), D.probesInterval t₀ m (o :: rest))) =
          (Probability.PMF.pi p').bind (fun Ω =>
            let D := P.fixIndexedScheme horizon opsAlphabet m₀ Ω
            PMF.pure (f₀ (D.runInterval (t₀ + 1) (d₀.run m).2 rest,
              D.probesInterval (t₀ + 1) (d₀.run m).2 rest))) := by
        refine Probability.PMF.bind_congr_on_support (Probability.PMF.pi p') _ _ fun Ω hΩ => ?_
        have hΩ₀ : Ω idx₀ = ω₀ := by
          have hmem := (Probability.PMF.mem_support_pi_iff p' Ω).mp hΩ idx₀
          simpa only [p', Function.update_self, PMF.mem_support_pure_iff] using hmem
        have hDstep : (P.fixIndexedScheme horizon opsAlphabet m₀ Ω).step t₀ o = d₀ := by
          simp only [fixIndexedScheme, ht₀, ↓reduceDIte, ho, idx₀] at hΩ₀ ⊢
          rw [hΩ₀]
        simp only [IndexedScheme.runInterval_cons, IndexedScheme.probesInterval_cons, hDstep, f₀]
      change _ = (P.runFrom (d₀.run m).2 rest).map f₀
      rw [hcongr, ← ih (d₀.run m).2 (t₀ + 1) p' (by omega)
        (fun o' ho' => halph o' (List.mem_cons_of_mem o ho')), PMF.map_bind]
      · simp only [PMF.pure_map]
      intro t o' ht
      have hne : (t, o') ≠ idx₀ := by
        intro heq
        have hval : t.val = t₀ := congrArg (fun x => x.1.val) heq
        omega
      simp only [p', Function.update_of_ne hne]
      exact hfresh t o' (by omega)
    simp_rw [hstep]
    rw [runFrom_cons, RandProbeTree.run_eq_coinLaw_bind_fixCoins, PMF.bind_bind]
    refine congrArg (PMF.bind (ProbOracleComp.coinLaw (P.step o))) (funext fun ω₀ => ?_)
    simp only [PMF.pure_bind]

/-- Sampling `D ← P.indexedSchemeLaw horizon opsAlphabet` and running `D` deterministically on any
sequence `ops` of length `≤ horizon` over `opsAlphabet` reproduces the exact `(transcript, probes)`
distribution `P.runSeq ops`. -/
theorem runSeq_eq_indexedSchemeLaw_bind [DecidableEq Op] [∀ o, Inhabited (Result o)]
    (P : Scheme Op Result cells w) {horizon : ℕ} {opsAlphabet : Finset Op} {ops : List Op}
    (hlen : ops.length ≤ horizon) (halph : ∀ o ∈ ops, o ∈ opsAlphabet) :
    P.runSeq ops =
      (P.indexedSchemeLaw horizon opsAlphabet).bind fun D =>
        PMF.pure ((D.runSeq ops).1, D.seqProbes ops) := by
  simp only [runSeq, indexedSchemeLaw, pmf_norm]
  congr 1 with m₀ : 1
  have hpi := P.runFrom_eq_pi_bind_runInterval horizon opsAlphabet m₀ m₀ 0 ops
    (fun idx => ProbOracleComp.coinLaw (P.step idx.2.val))
    (by omega) halph (fun _ _ _ => rfl)
  rw [← hpi]
  simp only [pmf_norm]
  rfl

/-- Expected sequence probes of `P` on `ops` equals the `indexedSchemeLaw`-average of
`D.seqProbes ops` whenever `ops.length ≤ horizon` and `∀ o ∈ ops, o ∈ opsAlphabet`. -/
theorem expectedSeqProbes_eq_indexedSchemeLaw_tsum [DecidableEq Op] [∀ o, Inhabited (Result o)]
    (P : Scheme Op Result cells w) {horizon : ℕ} {opsAlphabet : Finset Op} {ops : List Op}
    (hlen : ops.length ≤ horizon) (halph : ∀ o ∈ ops, o ∈ opsAlphabet) :
    P.expectedSeqProbes ops =
      ∑' D, (P.indexedSchemeLaw horizon opsAlphabet) D * (D.seqProbes ops : ℝ≥0∞) :=
  RandomizedCost.tsum_snd_eq_of_bind_pure (P.indexedSchemeLaw horizon opsAlphabet)
    (fun D => (D.runSeq ops).1) (fun D => D.seqProbes ops)
    (P.runSeq_eq_indexedSchemeLaw_bind hlen halph)

/-- Average single-step probe count of `D.step ops.length o` after `ops` over `P.indexedSchemeLaw`
equals `P.expectedStepProbes ops o`, provided `P.expectedSeqProbes ops ≠ ⊤`. -/
theorem tsum_indexedSchemeLaw_stepProbes [DecidableEq Op] [∀ o, Inhabited (Result o)]
    (P : Scheme Op Result cells w) {horizon : ℕ} {opsAlphabet : Finset Op}
    {ops : List Op} {o : Op} (hlen : ops.length + 1 ≤ horizon)
    (halph : ∀ x ∈ ops ++ [o], x ∈ opsAlphabet)
    (hfin : P.expectedSeqProbes ops ≠ ⊤) :
    ∑' D, (P.indexedSchemeLaw horizon opsAlphabet) D *
      (((D.step ops.length o).probes (D.runSeq ops).2 : ℕ) : ℝ≥0∞) =
      P.expectedStepProbes ops o := by
  let μ := P.indexedSchemeLaw horizon opsAlphabet
  have hlen1 : ops.length ≤ horizon := Nat.le_of_succ_le hlen
  have hlen2 : (ops ++ [o]).length ≤ horizon := by
    rw [List.length_append, List.length_singleton]
    exact hlen
  have halph1 : ∀ x ∈ ops, x ∈ opsAlphabet := fun x hx =>
    halph x (List.mem_append_left [o] hx)
  have hdet (D : IndexedScheme Op Result cells w) :
      ((D.seqProbes (ops ++ [o]) : ℕ) : ℝ≥0∞) =
        ((D.seqProbes ops : ℕ) : ℝ≥0∞) +
          (((D.step ops.length o).probes (D.runSeq ops).2 : ℕ) : ℝ≥0∞) := by
    unfold IndexedScheme.seqProbes IndexedScheme.runSeq
    rw [D.probesInterval_append, zero_add]
    simp only [IndexedScheme.probesInterval, add_zero, Nat.cast_add]
  have hsum :
      P.expectedSeqProbes ops +
        ∑' D, μ D * (((D.step ops.length o).probes (D.runSeq ops).2 : ℕ) : ℝ≥0∞) =
        P.expectedSeqProbes ops + P.expectedStepProbes ops o := by
    calc P.expectedSeqProbes ops +
          ∑' D, μ D * (((D.step ops.length o).probes (D.runSeq ops).2 : ℕ) : ℝ≥0∞)
        = (∑' D, μ D * (D.seqProbes ops : ℝ≥0∞)) +
            ∑' D, μ D * (((D.step ops.length o).probes (D.runSeq ops).2 : ℕ) : ℝ≥0∞) := by
          rw [P.expectedSeqProbes_eq_indexedSchemeLaw_tsum hlen1 halph1]
      _ = ∑' D, μ D * (D.seqProbes (ops ++ [o]) : ℝ≥0∞) := by
          rw [← tsum_add]
          refine tsum_congr fun D => ?_
          rw [hdet D, mul_add]
      _ = P.expectedSeqProbes (ops ++ [o]) :=
          (P.expectedSeqProbes_eq_indexedSchemeLaw_tsum hlen2 halph).symm
      _ = P.expectedSeqProbes ops + P.expectedStepProbes ops o :=
          P.expectedSeqProbes_append_singleton ops o
  exact (ENNReal.add_right_inj hfin).mp hsum

/-- **Averaging (coin-fixing) argument, the easy direction of Yao's principle [Yao1977], for
zero-error schemes (`IndexedScheme` over explicit finite `opsAlphabet`):** Suppose
`opsAlphabet : Finset Op` is a finite set of admissible operations, `correctSeqs` is any set of
oblivious operation sequences of length `≤ horizon` over `opsAlphabet` on which **every** supported
transcript of `P.runSeq ops` satisfies `Good ops` (zero-error / Las Vegas correctness;
bounded-error Monte Carlo schemes are out of scope), and `hardDist : PMF (List Op)` is any fixed
sequence distribution supported on sequences of length `≤ horizon` over `opsAlphabet`.

Then there exists a single deterministic `D_det : IndexedScheme Op Result cells w` (in the
time-aware step-indexed relaxation) in the support of `P.indexedSchemeLaw horizon opsAlphabet` that
satisfies `Good ops (D_det.runSeq ops).1` for every `ops ∈ correctSeqs` and incurs expected probes
over `hardDist` at most that of `P`. -/
theorem exists_det_indexedScheme_le_expectedSeqProbes
    [DecidableEq Op] [∀ o, Inhabited (Result o)]
    (P : Scheme Op Result cells w)
    (opsAlphabet : Finset Op) (horizon : ℕ)
    (correctSeqs : Set (List Op))
    (hcorrectSeqs : ∀ ops ∈ correctSeqs, ops.length ≤ horizon ∧ ∀ o ∈ ops, o ∈ opsAlphabet)
    (Good : List Op → List (Sigma Result) → Prop)
    (hcorr : ∀ ops ∈ correctSeqs, ∀ tr ∈ ((P.runSeq ops).map Prod.fst).support, Good ops tr)
    (hardDist : PMF (List Op))
    (hhardDist : ∀ ops ∈ hardDist.support, ops.length ≤ horizon ∧ ∀ o ∈ ops, o ∈ opsAlphabet) :
    ∃ D_det ∈ (P.indexedSchemeLaw horizon opsAlphabet).support,
      (∀ ops ∈ correctSeqs, Good ops (D_det.runSeq ops).1) ∧
      (∑' ops, hardDist ops * (D_det.seqProbes ops : ℝ≥0∞)) ≤
        ∑' ops, hardDist ops * P.expectedSeqProbes ops :=
  RandomizedCost.exists_mem_support_of_coinFixing (P.indexedSchemeLaw horizon opsAlphabet)
    hardDist P.runSeq (fun D ops => (D.runSeq ops).1) IndexedScheme.seqProbes correctSeqs Good hcorr
    (fun ops hops =>
      P.runSeq_eq_indexedSchemeLaw_bind (hcorrectSeqs ops hops).1 (hcorrectSeqs ops hops).2)
    (fun ops hops =>
      P.runSeq_eq_indexedSchemeLaw_bind (hhardDist ops hops).1 (hhardDist ops hops).2)

/-- Uniform-budget Yao averaging (easy direction) for zero-error schemes against oblivious
operation sequences (`Cslib.RandomizedCost.exists_mem_support_tsum_mul_le_of_coinFixing`): if
`P.expectedSeqProbes ops ≤ ε` for every `ops ∈ hardDist.support`, then some
`D_det ∈ (P.indexedSchemeLaw horizon opsAlphabet).support` satisfies `Good` on `correctSeqs` and
has average probe count `≤ ε` under `hardDist`. -/
theorem exists_det_indexedScheme_tsum_mul_le
    [DecidableEq Op] [∀ o, Inhabited (Result o)]
    (P : Scheme Op Result cells w)
    (opsAlphabet : Finset Op) (horizon : ℕ)
    (correctSeqs : Set (List Op))
    (hcorrectSeqs : ∀ ops ∈ correctSeqs, ops.length ≤ horizon ∧ ∀ o ∈ ops, o ∈ opsAlphabet)
    (Good : List Op → List (Sigma Result) → Prop)
    (hcorr : ∀ ops ∈ correctSeqs, ∀ tr ∈ ((P.runSeq ops).map Prod.fst).support, Good ops tr)
    (hardDist : PMF (List Op))
    (hhardDist : ∀ ops ∈ hardDist.support, ops.length ≤ horizon ∧ ∀ o ∈ ops, o ∈ opsAlphabet)
    {ε : ℝ≥0∞} (hε : ∀ ops ∈ hardDist.support, P.expectedSeqProbes ops ≤ ε) :
    ∃ D_det ∈ (P.indexedSchemeLaw horizon opsAlphabet).support,
      (∀ ops ∈ correctSeqs, Good ops (D_det.runSeq ops).1) ∧
      (∑' ops, hardDist ops * (D_det.seqProbes ops : ℝ≥0∞)) ≤ ε :=
  RandomizedCost.exists_mem_support_tsum_mul_le_of_coinFixing
    (P.indexedSchemeLaw horizon opsAlphabet) hardDist P.runSeq
    (fun D ops => (D.runSeq ops).1) IndexedScheme.seqProbes correctSeqs Good hcorr
    (fun ops hops =>
      P.runSeq_eq_indexedSchemeLaw_bind (hcorrectSeqs ops hops).1 (hcorrectSeqs ops hops).2)
    (fun ops hops =>
      P.runSeq_eq_indexedSchemeLaw_bind (hhardDist ops hops).1 (hhardDist ops hops).2)
    hε

/-- `[Fintype Op]` convenience wrapper for `exists_det_indexedScheme_le_expectedSeqProbes`,
instantiating `opsAlphabet := Finset.univ`. -/
theorem exists_det_indexedScheme_le_expectedSeqProbes_of_fintype
    [Fintype Op] [DecidableEq Op] [∀ o, Inhabited (Result o)]
    (P : Scheme Op Result cells w)
    (horizon : ℕ)
    (correctSeqs : Set (List Op))
    (hcorrectSeqs : ∀ ops ∈ correctSeqs, ops.length ≤ horizon)
    (Good : List Op → List (Sigma Result) → Prop)
    (hcorr : ∀ ops ∈ correctSeqs, ∀ tr ∈ ((P.runSeq ops).map Prod.fst).support, Good ops tr)
    (hardDist : PMF (List Op))
    (hhardDist : ∀ ops ∈ hardDist.support, ops.length ≤ horizon) :
    ∃ D_det ∈ (P.indexedSchemeLaw horizon Finset.univ).support,
      (∀ ops ∈ correctSeqs, Good ops (D_det.runSeq ops).1) ∧
      (∑' ops, hardDist ops * (D_det.seqProbes ops : ℝ≥0∞)) ≤
        ∑' ops, hardDist ops * P.expectedSeqProbes ops :=
  P.exists_det_indexedScheme_le_expectedSeqProbes Finset.univ horizon correctSeqs
    (fun ops hops => ⟨hcorrectSeqs ops hops, fun _ _ => Finset.mem_univ _⟩)
    Good hcorr hardDist
    (fun ops hops => ⟨hhardDist ops hops, fun _ _ => Finset.mem_univ _⟩)

/-! #### Random-initial-memory / coin-free-step specialization (`CellProbe.Scheme`) -/

/-- Distribution over time-invariant deterministic `CellProbe.Scheme`s induced by `P.init` when
every per-operation probe tree `P.step o` makes no private coin draws (`IsCoinFree`). -/
@[expose] noncomputable def schemeLaw (P : Scheme Op Result cells w)
    (hstep : ∀ o, (P.step o).IsCoinFree) :
    PMF (CellProbe.Scheme Op Result cells w) :=
  P.init.map fun m₀ => ⟨m₀, fun o => RandProbeTree.toProbeTree (P.step o) (hstep o)⟩

private theorem runFrom_eq_pure_of_isCoinFree (P : Scheme Op Result cells w)
    (hstep : ∀ o, (P.step o).IsCoinFree) (m₀ m : Mem cells w) (ops : List Op) :
    P.runFrom m ops =
      let D : CellProbe.Scheme Op Result cells w :=
        ⟨m₀, fun o => RandProbeTree.toProbeTree (P.step o) (hstep o)⟩
      PMF.pure (D.runFrom m ops, D.probesFrom m ops) := by
  induction ops generalizing m with
  | nil => rfl
  | cons o rest ih =>
    simp only [runFrom_cons, RandProbeTree.run_eq_pure_of_isCoinFree (P.step o) (hstep o) m,
      PMF.pure_bind]
    rw [ih ((RandProbeTree.toProbeTree (P.step o) (hstep o)).run m).2, PMF.pure_map]
    simp only [CellProbe.Scheme.runFrom_cons, CellProbe.Scheme.probesFrom_cons]

theorem runSeq_eq_schemeLaw_bind (P : Scheme Op Result cells w)
    (hstep : ∀ o, (P.step o).IsCoinFree) (ops : List Op) :
    P.runSeq ops =
      (P.schemeLaw hstep).bind fun D => PMF.pure ((D.runSeq ops).1, D.seqProbes ops) := by
  simp only [runSeq, schemeLaw, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind P.init) (funext fun m₀ => ?_)
  rw [P.runFrom_eq_pure_of_isCoinFree hstep m₀ m₀ ops, PMF.pure_map]
  rfl

theorem expectedSeqProbes_eq_schemeLaw_tsum (P : Scheme Op Result cells w)
    (hstep : ∀ o, (P.step o).IsCoinFree) (ops : List Op) :
    P.expectedSeqProbes ops =
      ∑' D, (P.schemeLaw hstep) D * (D.seqProbes ops : ℝ≥0∞) :=
  RandomizedCost.tsum_snd_eq_of_bind_pure (P.schemeLaw hstep)
    (fun D => (D.runSeq ops).1) (fun D => D.seqProbes ops)
    (P.runSeq_eq_schemeLaw_bind hstep ops)

/-- **Random-initial-memory / coin-free-step averaging argument [Yao1977] (`CellProbe.Scheme`):**
when randomness lives only in initial memory `P.init` and per-operation trees draw no private coins
(`∀ o, (P.step o).IsCoinFree`, so operations observe `P.init` only by probing cells), zero-error
averaging against oblivious operation sequences yields a time-invariant deterministic
`D_det : CellProbe.Scheme Op Result cells w` in `(P.schemeLaw hstep).support` preserving `Good` on
all `ops ∈ correctSeqs` and incurring at most `P`'s expected probes over `hardDist` — without
requiring `[DecidableEq Op]`, `opsAlphabet`, or `horizon` (bounded-error Monte Carlo schemes are
out of scope). -/
theorem exists_det_scheme_le_expectedSeqProbes
    (P : Scheme Op Result cells w)
    (hstep : ∀ o, (P.step o).IsCoinFree)
    (correctSeqs : Set (List Op))
    (Good : List Op → List (Sigma Result) → Prop)
    (hcorr : ∀ ops ∈ correctSeqs, ∀ tr ∈ ((P.runSeq ops).map Prod.fst).support, Good ops tr)
    (hardDist : PMF (List Op)) :
    ∃ D_det ∈ (P.schemeLaw hstep).support,
      (∀ ops ∈ correctSeqs, Good ops (D_det.runSeq ops).1) ∧
      (∑' ops, hardDist ops * (D_det.seqProbes ops : ℝ≥0∞)) ≤
        ∑' ops, hardDist ops * P.expectedSeqProbes ops :=
  RandomizedCost.exists_mem_support_of_coinFixing (P.schemeLaw hstep) hardDist P.runSeq
    (fun D ops => (D.runSeq ops).1) CellProbe.Scheme.seqProbes correctSeqs Good hcorr
    (fun ops _ => P.runSeq_eq_schemeLaw_bind hstep ops)
    (fun ops _ => P.runSeq_eq_schemeLaw_bind hstep ops)

end Scheme

end Randomized

/-! ### Operation-homomorphism pullbacks -/

section Pullback

variable {Op₁ Op₂ : Type*} {Result₁ : Op₁ → Type} {Result₂ : Op₂ → Type} {cells w : ℕ}

/-- Relabel transcript entries `Sigma Result₁ → Sigma Result₂` along an operation map `f` and
result equivalences `e`. -/
@[expose] def pullbackLabel (f : Op₁ → Op₂) (e : ∀ o, Result₂ (f o) ≃ Result₁ o) :
    Sigma Result₁ → Sigma Result₂
  | ⟨o, r⟩ => ⟨f o, (e o).symm r⟩

/-- `pullbackLabel f e` is injective whenever `f` is injective. -/
theorem pullbackLabel_injective {f : Op₁ → Op₂} (hf : Function.Injective f)
    (e : ∀ o, Result₂ (f o) ≃ Result₁ o) :
    Function.Injective (pullbackLabel f e) := by
  rintro ⟨o₁, r₁⟩ ⟨o₂, r₂⟩ h
  simp only [pullbackLabel, Sigma.mk.injEq] at h
  obtain ⟨hfo, hr⟩ := h
  obtain rfl : o₁ = o₂ := hf hfo
  exact Sigma.ext rfl (heq_of_eq ((e o₁).symm.injective (eq_of_heq hr)))

/-- Pull back a deterministic `IndexedScheme` along an operation map `f : Op₁ → Op₂` and result
equivalences `e : ∀ o, Result₂ (f o) ≃ Result₁ o`. -/
@[expose] def IndexedScheme.pullback (f : Op₁ → Op₂) (e : ∀ o, Result₂ (f o) ≃ Result₁ o)
    (D : IndexedScheme Op₂ Result₂ cells w) : IndexedScheme Op₁ Result₁ cells w where
  init := D.init
  step t o := e o <$> D.step t (f o)

theorem IndexedScheme.runInterval_pullback (f : Op₁ → Op₂) (e : ∀ o, Result₂ (f o) ≃ Result₁ o)
    (D : IndexedScheme Op₂ Result₂ cells w) (t : ℕ) (m : Mem cells w) (ops : List Op₁) :
    ((D.pullback f e).runInterval t m ops).1.map (pullbackLabel f e) =
      (D.runInterval t m (ops.map f)).1 ∧
    ((D.pullback f e).runInterval t m ops).2 =
      (D.runInterval t m (ops.map f)).2 ∧
    (D.pullback f e).probesInterval t m ops =
      D.probesInterval t m (ops.map f) := by
  induction ops generalizing t m with
  | nil =>
    simp only [List.map_nil, IndexedScheme.runInterval_nil, IndexedScheme.probesInterval_nil,
      and_self]
  | cons o rest ih =>
    have hrun : ((D.pullback f e).step t o).run m =
        (e o ((D.step t (f o)).run m).1, ((D.step t (f o)).run m).2) :=
      ProbeTree.run_map (e o) (D.step t (f o)) m
    have hpr : ((D.pullback f e).step t o).probes m = (D.step t (f o)).probes m :=
      ProbeTree.probes_map (e o) (D.step t (f o)) m
    obtain ⟨h1, h2, h3⟩ := ih (t + 1) ((D.step t (f o)).run m).2
    simp only [List.map_cons, IndexedScheme.runInterval_cons, IndexedScheme.probesInterval_cons,
      hrun, hpr, pullbackLabel, Equiv.symm_apply_apply]
    exact ⟨congrArg (_ :: ·) h1, h2, congrArg (_ + ·) h3⟩

theorem IndexedScheme.runSeq_pullback (f : Op₁ → Op₂) (e : ∀ o, Result₂ (f o) ≃ Result₁ o)
    (D : IndexedScheme Op₂ Result₂ cells w) (ops : List Op₁) :
    ((D.pullback f e).runSeq ops).1.map (pullbackLabel f e) =
      (D.runSeq (ops.map f)).1 ∧
    ((D.pullback f e).runSeq ops).2 =
      (D.runSeq (ops.map f)).2 ∧
    (D.pullback f e).seqProbes ops =
      D.seqProbes (ops.map f) :=
  D.runInterval_pullback f e 0 D.init ops

/-- Pull back a deterministic `Scheme` along an operation map `f : Op₁ → Op₂` and result
equivalences `e : ∀ o, Result₂ (f o) ≃ Result₁ o`. -/
@[expose] def Scheme.pullback (f : Op₁ → Op₂) (e : ∀ o, Result₂ (f o) ≃ Result₁ o)
    (P : Scheme Op₂ Result₂ cells w) : Scheme Op₁ Result₁ cells w where
  init := P.init
  step o := e o <$> P.step (f o)

theorem Scheme.toIndexed_pullback (f : Op₁ → Op₂) (e : ∀ o, Result₂ (f o) ≃ Result₁ o)
    (P : Scheme Op₂ Result₂ cells w) :
    (P.pullback f e).toIndexed = P.toIndexed.pullback f e :=
  rfl

/-- Pull back a `Randomized.Scheme` along an operation map `f : Op₁ → Op₂` and result equivalences
`e : ∀ o, Result₂ (f o) ≃ Result₁ o`. -/
@[expose] def Randomized.Scheme.pullback (f : Op₁ → Op₂) (e : ∀ o, Result₂ (f o) ≃ Result₁ o)
    (P : Randomized.Scheme Op₂ Result₂ cells w) : Randomized.Scheme Op₁ Result₁ cells w where
  init := P.init
  step o := e o <$> P.step (f o)

theorem Randomized.Scheme.runFrom_pullback (f : Op₁ → Op₂) (e : ∀ o, Result₂ (f o) ≃ Result₁ o)
    (P : Randomized.Scheme Op₂ Result₂ cells w) (m : Mem cells w) (ops : List Op₁) :
    ((P.pullback f e).runFrom m ops).map
        (Prod.map (Prod.map (List.map (pullbackLabel f e)) id) id) =
      P.runFrom m (ops.map f) := by
  induction ops generalizing m with
  | nil =>
    simp only [List.map_nil, Randomized.Scheme.runFrom_nil, PMF.pure_map, Prod.map_apply, id_eq]
  | cons o rest ih =>
    rw [List.map_cons, Randomized.Scheme.runFrom_cons, Randomized.Scheme.runFrom_cons]
    dsimp only [pullback]
    rw [RandProbeTree.run_map, PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind ((P.step (f o)).run m)) (funext fun x => ?_)
    rcases x with ⟨⟨r, m'⟩, c⟩
    dsimp only [Function.comp_def]
    rw [← ih m', PMF.map_comp, PMF.map_comp]
    refine congrArg (fun g => ((P.pullback f e).runFrom m' rest).map g)
      (funext fun ⟨⟨tr, m''⟩, c'⟩ => ?_)
    simp only [Function.comp_def, Prod.map_apply, id_eq, List.map_cons, pullbackLabel,
      Equiv.symm_apply_apply]

theorem Randomized.Scheme.runSeq_pullback (f : Op₁ → Op₂) (e : ∀ o, Result₂ (f o) ≃ Result₁ o)
    (P : Randomized.Scheme Op₂ Result₂ cells w) (ops : List Op₁) :
    ((P.pullback f e).runSeq ops).map (Prod.map (List.map (pullbackLabel f e)) id) =
      P.runSeq (ops.map f) := by
  unfold Randomized.Scheme.runSeq
  rw [PMF.map_bind]
  refine congrArg (PMF.bind P.init) (funext fun m₀ => ?_)
  rw [PMF.map_comp, ← P.runFrom_pullback f e m₀ ops, PMF.map_comp]
  rfl

theorem Randomized.Scheme.expectedStepProbes_pullback (f : Op₁ → Op₂)
    (e : ∀ o, Result₂ (f o) ≃ Result₁ o)
    (P : Randomized.Scheme Op₂ Result₂ cells w) (ops : List Op₁) (o : Op₁) :
    (P.pullback f e).expectedStepProbes ops o =
      P.expectedStepProbes (ops.map f) (f o) := by
  have hdist :
      (P.init.bind fun m₀ => (P.runFrom m₀ (ops.map f)).map Prod.fst) =
        ((P.pullback f e).init.bind fun m₀ =>
          ((P.pullback f e).runFrom m₀ ops).map Prod.fst).map
          (Prod.map (List.map (pullbackLabel f e)) id) := by
    rw [PMF.map_bind]
    refine congrArg (PMF.bind P.init) (funext fun m₀ => ?_)
    rw [← P.runFrom_pullback f e m₀ ops, PMF.map_comp, PMF.map_comp]
    rfl
  unfold Randomized.Scheme.expectedStepProbes
  rw [hdist, Probability.PMF.tsum_map_mul]
  refine tsum_congr fun ⟨tr, m⟩ => ?_
  simp only [Prod.map_apply, id_eq, pullback, RandProbeTree.expectedProbes_map]

theorem Randomized.Scheme.expectedSeqProbes_pullback (f : Op₁ → Op₂)
    (e : ∀ o, Result₂ (f o) ≃ Result₁ o)
    (P : Randomized.Scheme Op₂ Result₂ cells w) (ops : List Op₁) :
    (P.pullback f e).expectedSeqProbes ops = P.expectedSeqProbes (ops.map f) := by
  unfold Randomized.Scheme.expectedSeqProbes
  rw [← P.runSeq_pullback f e ops, Probability.PMF.tsum_map_mul]
  rfl

end Pullback

end Cslib.CellProbe
