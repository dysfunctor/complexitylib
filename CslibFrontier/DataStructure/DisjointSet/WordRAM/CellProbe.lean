/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.DisjointSet.WordRAM.Tarjan
public import CslibFrontier.DataStructure.CellProbe.OfWordRAM

/-!
# Deterministic Cell-Probe Disjoint-Set Realization with `O(m α(m, n))` Amortized Probes

This module is part of Milestone 1 / an unregistered deterministic cell-probe step toward `#5441`
(not yet a registered cited endpoint of [Tarjan1975] or [CLRS2009] §21.4): it
connects the Word-RAM disjoint-set `StateTransitionImpl` certificates of
`CslibFrontier.DataStructure.DisjointSet.WordRAM.Tarjan` to the deterministic cell-probe model via
`Cslib.DataStructure.WordRAM.StateTransitionImpl.toCellProbe` and `toCellProbeWide`, inheriting the
same upfront batch initialization, `same`/`union`/`numComponents` interface, separately charged
initialization, and `Nat.inverseAckermannTwo` shift convention documented there.

Because `subroutineCode` marks only `rBase` and `rLen` as persistent (`persistentRegCount = 2`),
and `toCellProbe_fst_heq` / `toCellProbeWide_fst_heq` identify the induced cell-probe schemes
across `impl`, `implAt d`, and `implWorstCase`, a **single fixed `m`-independent deterministic
`CellProbe.Scheme`** achieves all four bounds simultaneously whenever `Fits w (b + 2 * n + 1)`:

* **Standard `w`-bit layout (`cellProbeScheme`):** `2 * n + 3` cells of width `w` (`+4` probes/op
  for spilling the two persistent registers), with:
  - fresh initialization from zeroed cell memory simulated in at most `5 * n + 13` cell probes
    (`cellProbe_simInit_spec`);
  - worst-case `30 * Nat.log 2 n + 70` probes per operation (`cellProbe_worstCase_bound`);
  - two-parameter `m * (75 * Nat.inverseAckermannTwo m n + 55)` amortized probes on every
    operation sequence (`cellProbe_seqProbes_two_param`) and every adaptive client
    (`cellProbe_client_two_param`);
  - linear `130 * m` probes whenever `n * Nat.log 2 n ≤ m` (`cellProbe_seqProbes_linear_of_dense`).
* **Wide-cell layout (`cellProbeSchemeWide`):** `2 * n + 2` cells of width `2 * w` (`+2` probes/op),
  achieving `m * (75 * Nat.inverseAckermannTwo m n + 53)` amortized probes
  (`cellProbeWide_seqProbes_two_param`).

## Main definitions

* `Cslib.DataStructure.DisjointSet.WordRAM.initData`: canonical zeroed-memory initial `Data 17`
  with `rFrontier = b` and `rLen = n`.
* `Cslib.DataStructure.DisjointSet.WordRAM.cellProbeScheme`, `cellProbeSchemeWide`: fixed
  `m`-independent deterministic `CellProbe.Scheme`s on `2 * n + 3` (`w`-bit) and `2 * n + 2`
  (`2 * w`-bit) cells.
* `Cslib.DataStructure.DisjointSet.WordRAM.cellProbeImpl`, `cellProbeImplAt`,
  `cellProbeImplWorstCase`: deterministic `CellProbe.StateTransitionImpl` certificates over the
  same `cellProbeScheme`.

## Main results

* `persistentRegCount_subroutineCode`: `persistentRegCount subroutineCode = 2`.
* `cellProbe_simInit_spec`: fresh initialization takes at most `5 * n + 13` cell probes.
* `cellProbe_worstCase_bound`: worst-case `30 * Nat.log 2 n + 70` probes per operation.
* `cellProbe_seqProbes_two_param`, `cellProbe_client_two_param`: `O(m α(m, n))` amortized cell
  probes on oblivious sequences and adaptive clients.
* `cellProbe_seqProbes_linear_of_dense`: `130 * m` cell probes when `n * Nat.log 2 n ≤ m`.
* `cellProbeWide_seqProbes_two_param`: wide-cell `O(m α(m, n))` amortized probe bound.

## References

* [P. B. Miltersen, *Cell Probe Complexity — a Survey*, §1.2][Miltersen1999].
* [R. E. Tarjan, *Efficiency of a Good But Not Linear Set Union Algorithm*, JACM 22(2),
  pp. 215–225, 1975][Tarjan1975].
-/

public section

namespace Cslib.DataStructure.DisjointSet.WordRAM

open Cslib.WordRAM Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.DisjointSet Reg

private local instance instInhabitedOpResult {n : ℕ} (o : Op n) : Inhabited (Op.Result o) :=
  match o with
  | .same _ _ => inferInstanceAs (Inhabited Bool)
  | .union _ _ => inferInstanceAs (Inhabited Bool)
  | .numComponents => inferInstanceAs (Inhabited ℕ)

/-- Only `rBase` and `rLen` are persistent in `subroutineCode`. -/
theorem persistentRegCount_subroutineCode : persistentRegCount subroutineCode = 2 := by
  decide

/-- The single-spill wide cell width for `subroutineCode` is `2 * w`. -/
theorem wideSubroutineWidth_subroutineCode (w : ℕ) :
    wideSubroutineWidth subroutineCode w = 2 * w := by
  simp only [wideSubroutineWidth, persistentRegCount_subroutineCode]
  rfl

/-- Canonical zeroed-memory initial machine state with `rFrontier = b` and `rLen = n`. -/
@[expose] def initData (b n : ℕ) : Data 17 where
  regs i := if i = rFrontier then b else if i = rLen then n else 0
  mem _ := 0

/-- `initData b n` is `w`-bounded whenever `Fits w (b + 2 * n + 1)`. -/
theorem initData_bounded {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    (initData b n).Bounded w := by
  refine ⟨fun i => ?_, fun _ => fits_zero w⟩
  dsimp only [initData]
  split_ifs <;> fits

private theorem initData_frontier (b n : ℕ) : (initData b n).regs subroutineCode.frontierReg = b :=
  rfl

private theorem initData_params (b n : ℕ) :
    ∀ j : Fin 1, (initData b n).regs (subroutineCode.initParams j) = (![n] : Fin 1 → ℕ) j := by
  intro j
  fin_cases j
  rfl

/-! ## Standard `w`-bit Cell-Probe bridge (`2 * n + 3` cells, `+4` probes/op) -/

/-- Fixed `m`-independent deterministic `CellProbe.Scheme` for `DisjointSet.spec n` on
`(2 * n + 1) + persistentRegCount subroutineCode` (`= 2 * n + 3`) cells of width `w`. -/
noncomputable def cellProbeScheme {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    Scheme (Op n) Op.Result ((impl hfit).space + persistentRegCount subroutineCode) w :=
  ((impl hfit).toCellProbe (initData_bounded hfit) (initData_frontier b n)
    (initData_params b n)).1

/-- Single-parameter Tarjan `CellProbe.StateTransitionImpl` on `cellProbeScheme hfit`
(`initPotential = 0`, `charge = scaledCharge (UnionFind.tarjanCharge n) + 4`). -/
noncomputable def cellProbeImpl {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    Cslib.DataStructure.CellProbe.StateTransitionImpl (spec n) (cellProbeScheme hfit)
      (Partition.discrete n) :=
  ((impl hfit).toCellProbe (initData_bounded hfit) (initData_frontier b n)
    (initData_params b n)).2.val

private theorem cellProbeScheme_eq_implAt (d : ℕ) {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    ((implAt d hfit).toCellProbe (initData_bounded hfit) (initData_frontier b n)
      (initData_params b n)).1 = cellProbeScheme hfit :=
  eq_of_heq (WordRAM.StateTransitionImpl.toCellProbe_fst_heq (implAt d hfit) (impl hfit)
    rfl rfl rfl (initData_bounded hfit) (initData_frontier b n) (initData_params b n))

private theorem cellProbeScheme_eq_implWorstCase {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    ((implWorstCase hfit).toCellProbe (initData_bounded hfit) (initData_frontier b n)
      (initData_params b n)).1 = cellProbeScheme hfit :=
  eq_of_heq (WordRAM.StateTransitionImpl.toCellProbe_fst_heq (implWorstCase hfit) (impl hfit)
    rfl rfl rfl (initData_bounded hfit) (initData_frontier b n) (initData_params b n))

/-- Rank-shifted Tarjan `CellProbe.StateTransitionImpl` on the exact same `cellProbeScheme hfit`.
-/
noncomputable def cellProbeImplAt (d : ℕ) {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    Cslib.DataStructure.CellProbe.StateTransitionImpl (spec n) (cellProbeScheme hfit)
      (Partition.discrete n) :=
  cellProbeScheme_eq_implAt d hfit ▸
    ((implAt d hfit).toCellProbe (initData_bounded hfit) (initData_frontier b n)
      (initData_params b n)).2.val

/-- Worst-case `O(log n)` `CellProbe.StateTransitionImpl` on the exact same `cellProbeScheme hfit`.
-/
noncomputable def cellProbeImplWorstCase {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    Cslib.DataStructure.CellProbe.StateTransitionImpl (spec n) (cellProbeScheme hfit)
      (Partition.discrete n) :=
  cellProbeScheme_eq_implWorstCase hfit ▸
    ((implWorstCase hfit).toCellProbe (initData_bounded hfit) (initData_frontier b n)
      (initData_params b n)).2.val

/-- Fresh initialization from zeroed cell memory simulates `initFresh` in at most `5 * n + 13`
cell probes and leaves `(cellProbeScheme hfit).init` in memory. -/
theorem cellProbe_simInit_spec {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    ((impl hfit).simInit (initData b n)).run (fun _ => 0) =
        (PUnit.unit, (cellProbeScheme hfit).init) ∧
      ((impl hfit).simInit (initData b n)).probes (fun _ => 0) ≤ 5 * n + 13 := by
  obtain ⟨hrun, hpr⟩ :=
    (impl hfit).simInit_spec (initData_bounded hfit) (initData_frontier b n) (initData_params b n)
  refine ⟨hrun, hpr.trans ?_⟩
  rw [persistentRegCount_subroutineCode]
  change 5 + (5 * n + 6) + 2 ≤ 5 * n + 13
  omega

private theorem eqRec_initPotential {D : StateTransitionSpec} {s₀ : D.State} {S w : ℕ}
    {P₁ P₂ : Scheme D.Op D.Result S w} (h : P₁ = P₂)
    (C : Cslib.DataStructure.CellProbe.StateTransitionImpl D P₁ s₀) :
    (h ▸ C : Cslib.DataStructure.CellProbe.StateTransitionImpl D P₂ s₀).initPotential =
      C.initPotential := by
  cases h; rfl

private theorem eqRec_charge {D : StateTransitionSpec} {s₀ : D.State} {S w : ℕ}
    {P₁ P₂ : Scheme D.Op D.Result S w} (h : P₁ = P₂)
    (C : Cslib.DataStructure.CellProbe.StateTransitionImpl D P₁ s₀) (s : D.State) (o : D.Op) :
    (h ▸ C : Cslib.DataStructure.CellProbe.StateTransitionImpl D P₂ s₀).charge s o =
      C.charge s o := by
  cases h; rfl

private theorem eqRec_potential {D : StateTransitionSpec} {s₀ : D.State} {S w : ℕ}
    {P₁ P₂ : Scheme D.Op D.Result S w} (h : P₁ = P₂)
    (C : Cslib.DataStructure.CellProbe.StateTransitionImpl D P₁ s₀) (m : Mem S w) :
    (h ▸ C : Cslib.DataStructure.CellProbe.StateTransitionImpl D P₂ s₀).potential m =
      C.potential m := by
  cases h; rfl

private theorem cellProbe_charge_le {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    (p : Partition n) (o : Op n) :
    (cellProbeImpl hfit).charge p o ≤ 75 * Nat.inverseAckermann n + 55 := by
  have hprop := ((impl hfit).toCellProbe (initData_bounded hfit) (initData_frontier b n)
    (initData_params b n)).2.property.2 p o
  have hp := persistentRegCount_subroutineCode
  have hsc := scaledCharge_tarjan_le n p o
  change (cellProbeImpl hfit).charge p o =
    scaledCharge (UnionFind.tarjanCharge n) p o + 2 * persistentRegCount subroutineCode at hprop
  omega

private theorem cellProbeAt_props (d : ℕ) {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    (cellProbeImplAt d hfit).initPotential = 15 * (n * (Nat.inverseAckermannAt d n * max 1 d)) ∧
      ∀ p o, (cellProbeImplAt d hfit).charge p o ≤ 45 * Nat.inverseAckermannAt d n + 55 := by
  let S := (implAt d hfit).toCellProbe (initData_bounded hfit) (initData_frontier b n)
    (initData_params b n)
  refine ⟨(eqRec_initPotential (cellProbeScheme_eq_implAt d hfit) S.2.val).trans S.2.property.1,
    fun p o => ?_⟩
  have hchg := eqRec_charge (cellProbeScheme_eq_implAt d hfit) S.2.val p o
  have hprop := S.2.property.2 p o
  have hp := persistentRegCount_subroutineCode
  have hsc := scaledCharge_tarjanAt_le d n p o
  change (cellProbeImplAt d hfit).charge p o = S.2.val.charge p o at hchg
  change S.2.val.charge p o =
    scaledCharge (UnionFind.tarjanChargeAt d n) p o + 2 * persistentRegCount subroutineCode at hprop
  omega

/-- Worst-case per-operation cell-probe bound `30 * Nat.log 2 n + 70` on `cellProbeScheme hfit`. -/
theorem cellProbe_worstCase_bound {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {p : Partition n} {m : Mem ((impl hfit).space + persistentRegCount subroutineCode) w}
    (o : Op n) (hr : (cellProbeImplWorstCase hfit).rep p m) :
    ((cellProbeScheme hfit).step o).probes m ≤ 30 * Nat.log 2 n + 70 := by
  let S := (implWorstCase hfit).toCellProbe (initData_bounded hfit) (initData_frontier b n)
    (initData_params b n)
  have hprop := S.2.property.2 p o
  have hp := persistentRegCount_subroutineCode
  obtain ⟨_, _, _, hstep⟩ := (cellProbeImplWorstCase hfit).step_exec o hr trivial
  have hchg : (cellProbeImplWorstCase hfit).charge p o = S.2.val.charge p o :=
    eqRec_charge (cellProbeScheme_eq_implWorstCase hfit) S.2.val p o
  have hpot : ∀ m', (cellProbeImplWorstCase hfit).potential m' = 0 := fun m' =>
    (eqRec_potential (cellProbeScheme_eq_implWorstCase hfit) S.2.val m').trans
      (WordRAM.StateTransitionImpl.toCellProbe_potential_eq_zero (implWorstCase hfit)
        (fun _ => rfl) (initData_bounded hfit) (initData_frontier b n) (initData_params b n) m')
  rw [hpot, hpot, hchg, hprop] at hstep
  change ((cellProbeScheme hfit).step o).probes m + 0 ≤
    scaledCharge (UnionFind.charge n) p o + 2 * persistentRegCount subroutineCode + 0 at hstep
  cases o <;> simp only [scaledCharge, UnionFind.charge] at hstep <;> omega

private theorem cellProbe_probes_le_lt {w b n probes pot : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {ops : List (Op n)} (hlt : ops.length < n)
    (hv : (spec n).ValidHistory (Partition.discrete n) ops)
    (hpr : probes + pot ≤ (cellProbeImpl hfit).initPotential +
      (spec n).totalCost (cellProbeImpl hfit).charge (Partition.discrete n) ops) :
    probes ≤ ops.length * (75 * Nat.inverseAckermannTwo ops.length n + 55) := by
  have hinit : (cellProbeImpl hfit).initPotential = 0 :=
    ((impl hfit).toCellProbe (initData_bounded hfit) (initData_frontier b n)
      (initData_params b n)).2.property.1
  have hcost := (spec n).totalCost_le_length_mul _ _
    (fun p o _ => cellProbe_charge_le hfit p o) hv
  rw [Nat.inverseAckermannTwo_of_lt hlt]
  rw [hinit, Nat.zero_add] at hpr
  exact (Nat.le_add_right _ _).trans (hpr.trans hcost)

private theorem cellProbe_probes_le_ge {w b n probes pot : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {ops : List (Op n)} (hge : n ≤ ops.length)
    (hv : (spec n).ValidHistory (Partition.discrete n) ops)
    (hpr : probes + pot ≤ (cellProbeImplAt (ops.length / n + 1) hfit).initPotential +
      (spec n).totalCost (cellProbeImplAt (ops.length / n + 1) hfit).charge
        (Partition.discrete n) ops) :
    probes ≤ ops.length * (75 * Nat.inverseAckermannTwo ops.length n + 55) := by
  obtain ⟨hinit, hchg⟩ := cellProbeAt_props (ops.length / n + 1) hfit
  have hcost := (spec n).totalCost_le_length_mul _ _ (fun p o _ => hchg p o) hv
  rw [hinit] at hpr
  have hstep := ((Nat.le_add_right _ _).trans (hpr.trans (Nat.add_le_add_left hcost _))).trans_eq
    (Nat.add_comm _ _)
  exact hstep.trans (tarjan_two_param_combine ops.length n 4 hge)

/-- Unregistered deterministic cell-probe two-parameter `O(m α(m, n))` sequence step toward
`#5441` on `cellProbeScheme`: every operation sequence `ops` returns the
exact canonical transcript and incurs at most
`ops.length * (75 * Nat.inverseAckermannTwo ops.length n + 55)` cell probes. -/
theorem cellProbe_seqProbes_two_param {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    (ops : List (Op n)) :
    ((cellProbeScheme hfit).runSeq ops).1 = ((spec n).run (Partition.discrete n) ops).2 ∧
      (cellProbeScheme hfit).seqProbes ops ≤
        ops.length * (75 * Nat.inverseAckermannTwo ops.length n + 55) := by
  have hv := (spec n).validHistory_of_forall_valid (fun _ _ => trivial) (Partition.discrete n) ops
  rcases Nat.lt_or_ge ops.length n with hlt | hge
  · obtain ⟨hlbl, _, hpr⟩ := (cellProbeImpl hfit).runSeq_ofFn ops hv
    exact ⟨hlbl, cellProbe_probes_le_lt hfit hlt hv hpr⟩
  · obtain ⟨hlbl, _, hpr⟩ := (cellProbeImplAt (ops.length / n + 1) hfit).runSeq_ofFn ops hv
    exact ⟨hlbl, cellProbe_probes_le_ge hfit hge hv hpr⟩

/-- Unregistered deterministic cell-probe two-parameter `O(m α(m, n))` adaptive-client step toward
`#5441` on `cellProbeScheme hfit`. -/
theorem cellProbe_client_two_param {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    {β : Type*} (client : (spec n).Client β) :
    let m := ((spec n).clientHistory (Partition.discrete n) client).length
    ∃ m' traces,
      DataStructure.Executes (Cslib.DataStructure.CellProbe.ExecOp (cellProbeScheme hfit))
        client (cellProbeScheme hfit).init
        ((spec n).clientResult (Partition.discrete n) client) m' traces ∧
      DataStructure.total Cslib.DataStructure.CellProbe.OperationTrace.probes traces ≤
        m * (75 * Nat.inverseAckermannTwo m n + 55) := by
  intro m
  have hv := (spec n).validHistory_of_forall_valid (fun _ _ => trivial)
    (Partition.discrete n) ((spec n).clientHistory (Partition.discrete n) client)
  rcases Nat.lt_or_ge m n with hlt | hge
  · obtain ⟨m', traces, he, _, hpr⟩ := (cellProbeImpl hfit).run_client_amortized client hv
    exact ⟨m', traces, he, cellProbe_probes_le_lt hfit hlt hv hpr⟩
  · obtain ⟨m', traces, he, _, hpr⟩ :=
      (cellProbeImplAt (m / n + 1) hfit).run_client_amortized client hv
    exact ⟨m', traces, he, cellProbe_probes_le_ge hfit hge hv hpr⟩

/-- Dense linear `O(m)` cell-probe corollary of `cellProbe_seqProbes_two_param` (step toward
`#5441`): whenever `n * Nat.log 2 n ≤ ops.length`, total cell probes on
`cellProbeScheme hfit` are at most `130 * ops.length`. -/
theorem cellProbe_seqProbes_linear_of_dense {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    (ops : List (Op n)) (hdense : n * Nat.log 2 n ≤ ops.length) :
    (cellProbeScheme hfit).seqProbes ops ≤ 130 * ops.length := by
  have h := (cellProbe_seqProbes_two_param hfit ops).2
  rw [Nat.inverseAckermannTwo_eq_one_of_mul_log_le hdense] at h
  omega

/-! ## Wide-cell bridge (`2 * n + 2` cells of width `2 * w`, `+2` probes/op) -/

/-- Fixed `m`-independent wide-cell deterministic `CellProbe.Scheme` on `2 * n + 2` cells of width
`wideSubroutineWidth subroutineCode w` (`= 2 * w`). -/
noncomputable def cellProbeSchemeWide {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1)) :
    Scheme (Op n) Op.Result ((impl hfit).space + 1) (wideSubroutineWidth subroutineCode w) :=
  ((impl hfit).toCellProbeWide (initData_bounded hfit) (initData_frontier b n)
    (initData_params b n)).1

/-- Unregistered wide-cell `O(m α(m, n))` deterministic cell-probe sequence step toward `#5441`:
every sequence `ops` returns the exact canonical transcript within
`ops.length * (75 * Nat.inverseAckermannTwo ops.length n + 53)` cell probes. -/
theorem cellProbeWide_seqProbes_two_param {w b n : ℕ} (hfit : Fits w (b + 2 * n + 1))
    (ops : List (Op n)) :
    ((cellProbeSchemeWide hfit).runSeq ops).1 = ((spec n).run (Partition.discrete n) ops).2 ∧
      (cellProbeSchemeWide hfit).seqProbes ops ≤
        ops.length * (75 * Nat.inverseAckermannTwo ops.length n + 53) := by
  have hv := (spec n).validHistory_of_forall_valid (fun _ _ => trivial) (Partition.discrete n) ops
  have hwide : (if persistentRegCount subroutineCode = 0 then 0 else 2) = 2 := by
    rw [persistentRegCount_subroutineCode]; rfl
  rcases Nat.lt_or_ge ops.length n with hlt | hge
  · let S := (impl hfit).toCellProbeWide (initData_bounded hfit) (initData_frontier b n)
      (initData_params b n)
    obtain ⟨hlbl, _, hpr⟩ := S.2.val.runSeq_ofFn ops hv
    have hcost := (spec n).totalCost_le_length_mul S.2.val.charge
      (75 * Nat.inverseAckermann n + 53) (fun p o _ => by
        have hp := S.2.property.2 p o
        have hsc := scaledCharge_tarjan_le n p o
        change S.2.val.charge p o =
          scaledCharge (UnionFind.tarjanCharge n) p o +
            (if persistentRegCount subroutineCode = 0 then 0 else 2) at hp
        omega) hv
    have hinit : S.2.val.initPotential = 0 := S.2.property.1
    rw [Nat.inverseAckermannTwo_of_lt hlt]
    rw [hinit, Nat.zero_add] at hpr
    exact ⟨hlbl, (Nat.le_add_right _ _).trans (hpr.trans hcost)⟩
  · let d := ops.length / n + 1
    let S := (implAt d hfit).toCellProbeWide (initData_bounded hfit) (initData_frontier b n)
      (initData_params b n)
    have heq : S.1 = cellProbeSchemeWide hfit :=
      eq_of_heq (WordRAM.StateTransitionImpl.toCellProbeWide_fst_heq (implAt d hfit) (impl hfit)
        rfl rfl rfl (initData_bounded hfit) (initData_frontier b n) (initData_params b n))
    obtain ⟨hlbl, _, hpr⟩ := S.2.val.runSeq_ofFn ops hv
    have hcost := (spec n).totalCost_le_length_mul S.2.val.charge
      (45 * Nat.inverseAckermannAt d n + 53) (fun p o _ => by
        have hp := S.2.property.2 p o
        have hsc := scaledCharge_tarjanAt_le d n p o
        change S.2.val.charge p o =
          scaledCharge (UnionFind.tarjanChargeAt d n) p o +
            (if persistentRegCount subroutineCode = 0 then 0 else 2) at hp
        omega) hv
    have hpr' : S.1.seqProbes ops ≤
        15 * (n * (d.inverseAckermannAt n * max 1 d)) +
          ops.length * (45 * d.inverseAckermannAt n + 53) := by
      have h1 := (Nat.le_add_right _ _).trans (hpr.trans (Nat.add_le_add_left hcost _))
      rw [S.2.property.1] at h1
      exact h1
    rw [heq] at hlbl hpr'
    exact ⟨hlbl, (hpr'.trans_eq (Nat.add_comm _ _)).trans
      (tarjan_two_param_combine ops.length n 2 hge)⟩

end Cslib.DataStructure.DisjointSet.WordRAM
