/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.Common
public import CslibFrontier.DataStructure.WordRAM.Randomized.StateTransition
import CslibFrontier.Computability.WordRAM.FourRussians.Witnesses
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.SuppCases

/-!
# Fixed-Capacity Four-Russians Elimination for `StateTransitionImpl`

Compiles fixed-capacity data-structure implementations (`WordRAM.StateTransitionImpl` and
`WordRAM.Randomized.StateTransitionImpl`) using `MixedOpFamily` operations into plain
`Basis.standard` implementations with hidden lookup tables, assuming mid-operation memory
confinement outside the table footprint `[base, base + tabW)`.

## Main definitions

* `capSubroutine`: tags a fixed-capacity `SubroutineCode` over `F.toBasis B none none` with lookup
  table width caps `(Lc, Lf)`.
* `DetInitWritesOutside`, `DetStepWritesOutside`, `RandInitWritesOutside`, `RandStepWritesOutside`:
  mid-operation store confinement outside `[lo, hi)` (plus `.toRandomized` lifting bridges).

## Main results

* `elimMixed_stateTransition`, `elimFriendly_space_stateTransition`,
  `elimFriendly_fullWord_stateTransition`: deterministic fixed-capacity table elimination.
* `elimMixed_randStateTransition`, `elimFriendly_space_randStateTransition`,
  `elimFriendly_fullWord_randStateTransition`: randomized fixed-capacity table elimination.

## Implementation notes

Section 2 and the setup/parameter wrappers (`wrapSubroutine`, `wrapSubroutineFullWord`,
`aux_mem_footprint_sub`, `rand_setup_time_le`, `wrap_initParams_props`,
`wrap_fw_initParams_props`, `exists_mixed_lower_ctx`, `exists_fw_lower_ctx`,
`mixed_wrap_initPrefix`, `fw_initPrefix_core`, `mixed_setup_ok`, `fw_setup_ok`,
`sub_span_exec_wrap`, `sub_span_exec_fw`, and auxiliary register lemmas) are exposed as shared
plumbing for `ObliviousFixed` (21 promoted declarations).
-/

public section

namespace Cslib.DataStructure.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.FourRussians
open Cslib.DataStructure Cslib.DataStructure.WordRAM
open Cslib.DataStructure.SeedCoupled (CoupledState)
open scoped ENNReal

universe u v z

/-! ## §1. Subroutine Tagging and Mid-Operation Memory Confinement -/

/-- Tag a fixed-capacity `SubroutineCode` over `F.toBasis B none none` with `(Lc, Lf)`. -/
@[expose] def capSubroutine {F : MixedOpFamily} {B : Basis} {r_ds k_init : ℕ} (Lc Lf : ℕ)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis B none none) r_ds k_init) :
    Cslib.WordRAM.SubroutineCode (F.toBasis B (some Lc) (some Lf)) r_ds k_init where
  allocSpan := capMixedCode Lc Lf P.allocSpan
  initSetup := capMixedCode Lc Lf P.initSetup
  code := capMixedCode Lc Lf P.code
  frontierReg := P.frontierReg
  baseReg := P.baseReg
  initParams := P.initParams
  curReg := P.curReg
  zeroReg := P.zeroReg
  oneReg := P.oneReg
  incCur := capMixedOp Lc Lf P.incCur
  input := P.input
  output := P.output

section WritesOutside

variable {B : Basis} {r_ds k_init w base : ℕ}
  {P : Cslib.WordRAM.SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
  {params : Fin k_init → ℕ} {s₀ : D.State}

/-- Deterministic setup of `C` makes every `.store` write outside `[lo, hi)`. -/
@[expose] def DetInitWritesOutside (lo hi : ℕ)
    (C : WordRAM.StateTransitionImpl P D w base params s₀) : Prop :=
  ∀ {x₁ : Data r_ds},
    x₁.Bounded w → x₁.regs P.baseReg = base → x₁.regs P.frontierReg = base + C.space →
    (∀ j, x₁.regs (P.initParams j) = params j) →
    (∀ a ∈ (Block.mk base C.space).footprint, x₁.mem a = 0) →
    ∃ y n ts, n ≤ C.setupTime ∧ TraceExec w P.initSetup x₁ y n ts ∧
      (∀ a ∈ Probe.writes ts, a < lo ∨ hi ≤ a) ∧
      y.regs P.frontierReg = base + C.space ∧ C.rep s₀ y ∧
      C.potential y ≤ C.initPotential ∧ Modifies (Block.mk base C.space).footprint x₁.mem y.mem

/-- Deterministic steps of `C` make every `.store` write outside `[lo, hi)`. -/
@[expose] def DetStepWritesOutside (lo hi : ℕ)
    (C : WordRAM.StateTransitionImpl P D w base params s₀) : Prop :=
  ∀ {s : D.State} {x : Data r_ds} (o : D.Op),
    C.rep s x → D.valid s o → C.argMatch o x.regs →
    ∃ y s' a n ts, TraceExec w P.code x y n ts ∧
      (∀ addr ∈ Probe.writes ts, addr < lo ∨ hi ≤ addr) ∧
      D.step s o s' a ∧ C.decode o y.regs = some a ∧ C.rep s' y ∧
      Modifies (Block.mk base C.space).footprint x.mem y.mem ∧
      n + C.potential y ≤ C.charge s o + C.potential x

/-- Randomized setup of `C` executes via `ExecCodeDistAvoid lo hi`. -/
@[expose] def RandInitWritesOutside (lo hi : ℕ)
    (C : Randomized.StateTransitionImpl P D w base params s₀) : Prop :=
  ∀ {x₁ : Data r_ds},
    x₁.Bounded w → x₁.regs P.baseReg = base → x₁.regs P.frontierReg = base + C.space →
    (∀ j, x₁.regs (P.initParams j) = params j) →
    (∀ a ∈ (Block.mk base C.space).footprint, x₁.mem a = 0) →
    ∃ ν₀ : PMF (C.Seed × Data r_ds),
      ExecCodeDistAvoid lo hi w P.initSetup x₁ (ν₀.map Prod.snd) C.setupTime ∧
      (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
      ∀ p ∈ ν₀.support,
        p.2.regs P.frontierReg = base + C.space ∧ C.rep p.1 s₀ p.2 ∧
        C.potential p.1 p.2 ≤ C.initPotential ∧
        Modifies (Block.mk base C.space).footprint x₁.mem p.2.mem

/-- Randomized steps of `C` execute via `ExecCodeDistAvoid lo hi`. -/
@[expose] def RandStepWritesOutside (lo hi : ℕ)
    (C : Randomized.StateTransitionImpl P D w base params s₀) : Prop :=
  ∀ (o : D.Op) (ν : PMF (CoupledState C.Seed D.State (Data r_ds))),
    (C.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
    (∀ θ, (ν.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ) →
    (∀ t ∈ ν.support, D.valid t.state o ∧ C.rep t.seed t.state t.data ∧ C.argMatch o t.data.regs) →
    ∃ (μ_step : CoupledState C.Seed D.State (Data r_ds) →
        PMF (CoupledState C.Seed D.State (Data r_ds)))
      (T_step : CoupledState C.Seed D.State (Data r_ds) → ℝ≥0∞),
      (∀ t ∈ ν.support,
        ExecCodeDistAvoid lo hi w P.code t.data ((μ_step t).map CoupledState.data) (T_step t) ∧
        ∀ q ∈ (μ_step t).support,
          ∃ a : D.Result o,
            D.step t.state o q.state a ∧ C.decode o q.data.regs = some a ∧
            C.rep q.seed q.state q.data ∧
            Modifies (Block.mk base C.space).footprint t.data.mem q.data.mem) ∧
      (∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw θ') ∧
      (C.singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
      (∑' t, ν t * (T_step t + ∑' q, μ_step t q * (C.potential q.seed q.data : ℝ≥0∞))) ≤
        ∑' t, ν t * ((C.charge t.state o : ℝ≥0∞) + (C.potential t.seed t.data : ℝ≥0∞))

end WritesOutside

/-- Lift deterministic setup store confinement across `WordRAM.StateTransitionImpl.toRandomized`. -/
theorem DetInitWritesOutside.toRandomized {B : Basis} {r_ds k_init w base lo hi : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    {C : WordRAM.StateTransitionImpl P D w base params s₀}
    (h : DetInitWritesOutside lo hi C) : RandInitWritesOutside lo hi C.toRandomized := by
  dsimp only [RandInitWritesOutside, WordRAM.StateTransitionImpl.toRandomized]
  intro x₁ hx₁ hb hfr hpar hz
  obtain ⟨y, n, ts, hn, ht, ho, hfr', hyrep, hpot, hmod⟩ := h hx₁ hb hfr hpar hz
  refine ⟨PMF.pure ((), y), ?_, fun θ => by
      cases θ
      simp only [PMF.pure_map, one_mul, le_rfl],
    fun p hp => by
      supp_cases hp
      exact ⟨hfr', hyrep, hpot, hmod⟩⟩
  rw [PMF.pure_map]
  exact (ExecCodeDistAvoid.of_traceExec ht ho).mono (Nat.cast_le.mpr hn)

/-- Lift deterministic step store confinement across `WordRAM.StateTransitionImpl.toRandomized`. -/
theorem DetStepWritesOutside.toRandomized {B : Basis} {r_ds k_init w base lo hi : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    {C : WordRAM.StateTransitionImpl P D w base params s₀}
    (h : DetStepWritesOutside lo hi C) : RandStepWritesOutside lo hi C.toRandomized := by
  dsimp only [RandStepWritesOutside, WordRAM.StateTransitionImpl.toRandomized]
  intro o ν _ _ hsupp
  obtain ⟨μ_step, T_step, hstep, hseed, hsingle, hamort⟩ :=
    SeedCoupled.step_ofDet (.unconditional (PMF.pure ()) 1) le_rfl
      CoupledState.seed CoupledState.state CoupledState.data
      C.potential C.charge o (fun s' y _ => ⟨(), s', y⟩)
      (fun s x => D.valid s o ∧ C.rep s x ∧ C.argMatch o x.regs)
      (fun s x y s' a n =>
        ∃ ts, TraceExec w P.code x y n ts ∧ (∀ addr ∈ Probe.writes ts, addr < lo ∨ hi ≤ addr) ∧
          D.step s o s' a ∧ C.decode o y.regs = some a ∧ C.rep s' y ∧
          Modifies (Block.mk base C.space).footprint x.mem y.mem)
      ν hsupp fun ⟨hv, hrep, harg⟩ => by
        obtain ⟨y, s', a, n, ts, ht, ho, hstep, hdec, hrep', hmod, hpot⟩ := h o hrep hv harg
        exact ⟨y, s', a, n, ⟨ts, ht, ho, hstep, hdec, hrep', hmod⟩, hpot⟩
  refine ⟨μ_step, T_step, fun t ht => ?_, hseed, hsingle, hamort⟩
  obtain ⟨y, s', a, n, hμ, hT, ts, ht', ho, hstep_a, hdec, hrep', hmod⟩ := hstep t ht
  refine ⟨?_, fun q hq => ?_⟩
  · rw [hμ, hT, PMF.pure_map]
    exact ExecCodeDistAvoid.of_traceExec ht' ho
  · rw [hμ, PMF.mem_support_pure_iff] at hq
    exact hq ▸ ⟨a, hstep_a, hdec, hrep', hmod⟩

/-! ## §2. Shared Fixed-Capacity Lowering Helpers -/

/-- Derive `7 ≤ mScr` from `B.buildScr ≤ mScr`. -/
theorem hm7_of_buildScr {qTab mScr : ℕ} {B : BankSpec qTab} (hmB : B.buildScr ≤ mScr) :
    7 ≤ mScr :=
  Nat.le_trans (by decide : 7 ≤ 16) ((Nat.le_add_left 16 _).trans hmB)

/-- Wrap a `SubroutineCode` over `F.toBasis .standard none none` into `Basis.standard` with
`k_init + 3` initialization parameters `(params, Lc, Lf, w)`. Sets `incCur` directly to standard
`curReg ← curReg + oneReg` so `incCur_eval` holds unconditionally without requiring
`P.incCur.IsStandard`. -/
@[expose] def wrapSubroutine {F : MixedOpFamily} {r_ds k_init qTab nScr : ℕ} (B : BankSpec qTab)
    (mScr : ℕ) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init) :
    Cslib.WordRAM.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) (k_init + 3) where
  allocSpan := wrapAllocSpanBody B mScr (hm7_of_buildScr hmB) P.allocSpan P.frontierReg P.baseReg
  initSetup := .seq (wrapInitPrefixBody B mScr hmB P.allocSpan P.frontierReg)
    (compileMixedSubCode hmS emitOp P.initSetup)
  code := compileMixedSubCode hmS emitOp P.code
  frontierReg := subFrontierReg r_ds qTab mScr
  baseReg := subBaseReg r_ds qTab mScr
  initParams := Fin.addCases (fun j => Fin.castAdd _ (P.initParams j))
    ![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr]
  curReg := Fin.castAdd _ P.curReg
  zeroReg := Fin.castAdd _ P.zeroReg
  oneReg := Fin.castAdd _ P.oneReg
  incCur := Op.bin .add (Fin.castAdd _ P.curReg) (Fin.castAdd _ P.curReg) (Fin.castAdd _ P.oneReg)
  input := Fin.addCases P.input (fun _ => false)
  output := Fin.castAdd _ P.output

/-- Full-word `L = w` wrapper keeping exact `k_init` initialization parameters via `Op.width`; uses
standard `curReg ← curReg + oneReg` for `incCur` (matching `wrapSubroutine`). -/
@[expose] def wrapSubroutineFullWord {F : MixedOpFamily} {r_ds k_init qTab nScr : ℕ}
    (B : BankSpec qTab) (mScr : ℕ) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init) :
    Cslib.WordRAM.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k_init where
  allocSpan := .seq (initFullWordParamsCode r_ds qTab mScr)
    (wrapAllocSpanBody B mScr (hm7_of_buildScr hmB) P.allocSpan P.frontierReg P.baseReg)
  initSetup := .seq (initFullWordParamsCode r_ds qTab mScr)
    (.seq (wrapInitPrefixBody B mScr hmB P.allocSpan P.frontierReg)
      (compileMixedSubCode hmS emitOp P.initSetup))
  code := compileMixedSubCode hmS emitOp P.code
  frontierReg := subFrontierReg r_ds qTab mScr
  baseReg := subBaseReg r_ds qTab mScr
  initParams j := Fin.castAdd _ (P.initParams j)
  curReg := Fin.castAdd _ P.curReg
  zeroReg := Fin.castAdd _ P.zeroReg
  oneReg := Fin.castAdd _ P.oneReg
  incCur := Op.bin .add (Fin.castAdd _ P.curReg) (Fin.castAdd _ P.curReg) (Fin.castAdd _ P.oneReg)
  input := Fin.addCases P.input (fun _ => false)
  output := Fin.castAdd _ P.output

private theorem wrap_not_readsWidth {F : MixedOpFamily} {r_ds k_init qTab nScr mScr : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    {emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r'}
    (hnw : ∀ {r'} env i rk rx dst scr, ¬(emitOp (r' := r') env i rk rx dst scr).ReadsWidth)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init) :
    (¬P.allocSpan.ReadsWidth →
      ¬(wrapSubroutine B mScr hmB hmS emitOp P).allocSpan.ReadsWidth) ∧
    (¬P.allocSpan.ReadsWidth → ¬P.initSetup.ReadsWidth →
      ¬(wrapSubroutine B mScr hmB hmS emitOp P).initSetup.ReadsWidth) ∧
    (¬P.code.ReadsWidth → ¬(wrapSubroutine B mScr hmB hmS emitOp P).code.ReadsWidth) := by
  have hall (h : ¬P.allocSpan.ReadsWidth) :
      ¬(wrapAllocSpanBody B mScr (hm7_of_buildScr hmB)
        P.allocSpan P.frontierReg P.baseReg).ReadsWidth := by
    intro hr
    simp only [wrapAllocSpanBody, Code.ReadsWidth] at hr
    rcases hr with hr | hr | hr | hr | hr | (hr | hr) | hr <;>
      first
      | exact bankSpanCode_not_readsWidth _ _ _ _ _ _ hr
      | exact toBaseCode_not_readsWidth h ((Code.readsWidth_rename _ _).mp hr)
      | cases hr
  refine ⟨hall, fun ha hi hr => ?_, fun hc => compileMixedSubCode_not_readsWidth hmS hnw hc⟩
  simp only [wrapSubroutine, wrapInitPrefixBody, Code.ReadsWidth] at hr
  rcases hr with (hr | hr | hr | hr | hr) | hr <;>
    first
    | exact buildBankCode_not_readsWidth B _ _ _ _ _ _ hr
    | exact bankSpanCode_not_readsWidth _ _ _ _ _ _ hr
    | exact toBaseCode_not_readsWidth ha ((Code.readsWidth_rename _ _).mp hr)
    | exact clearRangeCode_not_readsWidth _ _ _ hr
    | exact compileMixedSubCode_not_readsWidth hmS hnw hi hr
    | cases hr

private theorem fits_lc_of_aux {r_ds qTab mScr w tabBase space' Lc Lf : ℕ} {B : BankSpec qTab}
    {d : Data (r_ds + subAuxCount qTab mScr)} (hd : d.Bounded w)
    (haux : ∀ j, d.regs (Fin.natAdd r_ds j) = subAuxRegs B mScr tabBase space' w Lc Lf j) :
    Fits w Lc := by
  have h := hd.1 (Fin.natAdd r_ds ⟨0, by
    dsimp only [subAuxCount]
    omega⟩)
  rw [haux] at h
  exact h

private theorem castAdd_ne_aux {r_ds qTab mScr : ℕ} (a : Fin r_ds)
    (b : Fin (r_ds + subAuxCount qTab mScr)) (hb : r_ds ≤ b.val) :
    Fin.castAdd (subAuxCount qTab mScr) a ≠ b :=
  Fin.ne_of_val_ne (by
    have := a.isLt
    rw [Fin.val_castAdd]
    omega)

/-- Distinctness of the clear registers `(curReg, zeroReg, oneReg, baseReg, frontierReg)` after
wrapping into `r_ds + subAuxCount qTab mScr`. -/
theorem sub_clear_nodup {B : Basis} {r_ds k_init qTab mScr : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds k_init}
    (hclear : [P.curReg, P.zeroReg, P.oneReg, P.baseReg, P.frontierReg].Nodup) :
    [Fin.castAdd (subAuxCount qTab mScr) P.curReg,
      Fin.castAdd (subAuxCount qTab mScr) P.zeroReg,
      Fin.castAdd (subAuxCount qTab mScr) P.oneReg,
      subBaseReg r_ds qTab mScr, subFrontierReg r_ds qTab mScr].Nodup := by
  have h1 := hclear.sublist (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))
  have h3 := h1.map (Fin.castAdd_injective r_ds (subAuxCount qTab mScr))
  have hbf : subBaseReg r_ds qTab mScr ≠ subFrontierReg r_ds qTab mScr :=
    Fin.ne_of_val_ne (by
      dsimp only [subBaseReg, subFrontierReg]
      omega)
  have hb_ge : r_ds ≤ (subBaseReg r_ds qTab mScr).val := Nat.le_add_right r_ds 2
  have hf_ge : r_ds ≤ (subFrontierReg r_ds qTab mScr).val := Nat.le_add_right r_ds 4
  simp only [List.map, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at h3 ⊢
  obtain ⟨⟨hcz, hco⟩, hzo, _⟩ := h3
  exact ⟨⟨hcz, hco, castAdd_ne_aux _ _ hb_ge, castAdd_ne_aux _ _ hf_ge⟩,
    ⟨hzo, castAdd_ne_aux _ _ hb_ge, castAdd_ne_aux _ _ hf_ge⟩,
    ⟨castAdd_ne_aux _ _ hb_ge, castAdd_ne_aux _ _ hf_ge⟩, hbf, not_false, List.nodup_nil⟩

/-- Evaluation of the wrapped `incCur` instruction `curReg ← curReg + oneReg`. -/
theorem sub_incCur_eval {r_ds qTab mScr w : ℕ}
    {inc : Op .standard (r_ds + subAuxCount qTab mScr)}
    {cur' one' : Fin (r_ds + subAuxCount qTab mScr)}
    (curReg oneReg : Fin r_ds)
    (hinc : inc = Op.bin .add (Fin.castAdd (subAuxCount qTab mScr) curReg)
      (Fin.castAdd (subAuxCount qTab mScr) curReg) (Fin.castAdd (subAuxCount qTab mScr) oneReg))
    (hcur : cur' = Fin.castAdd (subAuxCount qTab mScr) curReg)
    (hone : one' = Fin.castAdd (subAuxCount qTab mScr) oneReg)
    {x : Data (r_ds + subAuxCount qTab mScr)}
    (h1 : x.regs one' = 1) (hfit : Fits w (x.regs cur' + 1)) :
    inc.eval w x = some (x.set cur' (x.regs cur' + 1)) := by
  subst hinc hcur hone
  simp only [Op.eval_bin, BinOp.eval.eq_def, h1, Data.put_of_fits hfit]

/-- Inclusion of the client memory footprint `[base + tabW, base + tabW + C_space)` inside
`[base, base + space')`. -/
theorem aux_mem_footprint_sub {base tabW C_space space' : ℕ}
    (hle : tabW + C_space ≤ space') :
    (Block.mk (base + tabW) C_space).footprint ⊆ (Block.mk base space').footprint := by
  intro a ha
  simp only [Block.mem_footprint, Block.Owns] at ha ⊢
  omega

private theorem sub_arguments_fit {B : Basis} {r_ds k_init w qTab mScr : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds k_init} {D : StateTransitionSpec.{u, v, z}}
    {encode : D.Op → Fin r_ds → ℕ}
    (harg_fit : ∀ {s} (o : D.Op), D.valid s o → ∀ i, P.input i = true → Fits w (encode o i))
    {s : D.State} (o : D.Op) (hv : D.valid s o) (i : Fin (r_ds + subAuxCount qTab mScr))
    (hi : Fin.addCases P.input (fun _ => false) i = true) :
    Fits w (Fin.addCases (encode o) (fun _ => 0) i) := by
  refine Fin.addCases (motive := fun i => Fin.addCases P.input (fun _ => false) i = true →
      Fits w (Fin.addCases (encode o) (fun _ => 0) i))
    (fun a ha => ?_) (fun b hb => ?_) i hi
  · rw [Fin.addCases_left] at ha ⊢
    exact harg_fit o hv a ha
  · rw [Fin.addCases_right] at hb
    exact absurd hb Bool.false_ne_true

private theorem sub_encode_matches {r_ds qTab mScr : ℕ} {D : StateTransitionSpec.{u, v, z}}
    (input : Fin r_ds → Bool) (encode : D.Op → Fin r_ds → ℕ)
    (argMatch : D.Op → (Fin r_ds → ℕ) → Prop)
    (hm : ∀ (o : D.Op) (regs : Fin r_ds → ℕ),
      argMatch o (fun i => if input i = true then encode o i else regs i))
    (o : D.Op) (regs : Fin (r_ds + subAuxCount qTab mScr) → ℕ) :
    argMatch o (fun i =>
      if Fin.addCases input (fun _ => false) (Fin.castAdd (subAuxCount qTab mScr) i) = true then
        Fin.addCases (encode o) (fun _ => 0) (Fin.castAdd (subAuxCount qTab mScr) i)
      else regs (Fin.castAdd (subAuxCount qTab mScr) i)) := by
  simp only [Fin.addCases_left]
  exact hm o (regs ∘ Fin.castAdd (subAuxCount qTab mScr))

private theorem sub_rep_supported {qTab r_ds w base space space' Lc Lf : ℕ} (B : BankSpec qTab)
    (mScr : ℕ) (P_in : Fin r_ds → Bool) (C_rep : Data r_ds → Prop)
    (hC_sup : ∀ {x x' : Data r_ds},
      (∀ i, P_in i = false → x'.regs i = x.regs i) →
      (∀ a ∈ (Block.mk (base + B.tableWords Lc Lf) space).footprint, x'.mem a = x.mem a) →
      x'.Bounded w → C_rep x → C_rep x')
    {z z' : Data (r_ds + subAuxCount qTab mScr)} (scrW : ℕ)
    (hsp : space' = B.tableWords Lc Lf + max space scrW)
    (hreg : ∀ i, Fin.addCases P_in (fun _ => false) i = false → z'.regs i = z.regs i)
    (hmem : ∀ a ∈ (Block.mk base space').footprint, z'.mem a = z.mem a)
    (hz' : z'.Bounded w) (hrepB : (B.bank base w Lc Lf).Rep z.mem)
    (haux : ∀ j, z.regs (Fin.natAdd r_ds j) = subAuxRegs B mScr base space' w Lc Lf j)
    (hrepC : C_rep (z.comap (Fin.castAdd (subAuxCount qTab mScr)))) :
    (B.bank base w Lc Lf).Rep z'.mem ∧ z'.Bounded w ∧
      (∀ j, z'.regs (Fin.natAdd r_ds j) = subAuxRegs B mScr base space' w Lc Lf j) ∧
      C_rep (z'.comap (Fin.castAdd (subAuxCount qTab mScr))) := by
  refine ⟨bank_rep_preserves_outside hrepB (fun a ha1 ha2 =>
      hmem a (Block.mem_footprint.mpr ⟨ha1, by
        dsimp only [Block.Owns]
        omega⟩)),
    hz', fun j => (hreg (Fin.natAdd r_ds j) (Fin.addCases_right j)).trans (haux j), ?_⟩
  exact hC_sup (x := z.comap _) (x' := z'.comap _)
    (fun i hi => hreg (Fin.castAdd _ i) ((Fin.addCases_left i).trans hi))
    (fun a ha => hmem a (aux_mem_footprint_sub (by
      rw [hsp]
      exact Nat.add_le_add_left (le_max_left _ _) _) ha))
    (hz'.comap _) hrepC

/-- Lifted initialization parameters avoid the clear registers under `wrapSubroutineFullWord`. -/
theorem sub_params_not_clear_fw {B : Basis} {r_ds k_init qTab mScr : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds k_init}
    (hnc : ∀ j, P.initParams j ∉ [P.curReg, P.zeroReg, P.oneReg]) (j : Fin k_init) :
    Fin.castAdd (subAuxCount qTab mScr) (P.initParams j) ∉
      [Fin.castAdd (subAuxCount qTab mScr) P.curReg,
        Fin.castAdd (subAuxCount qTab mScr) P.zeroReg,
        Fin.castAdd (subAuxCount qTab mScr) P.oneReg] := by
  have hj := hnc j
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj ⊢
  obtain ⟨hc, hz, ho⟩ := hj
  exact ⟨(Fin.castAdd_injective _ _).ne hc, (Fin.castAdd_injective _ _).ne hz,
    (Fin.castAdd_injective _ _).ne ho⟩

private theorem castAdd_ne_init3 {r_ds qTab mScr : ℕ} (a : Fin r_ds) :
    Fin.castAdd (subAuxCount qTab mScr) a ≠ subLcReg r_ds qTab mScr ∧
      Fin.castAdd (subAuxCount qTab mScr) a ≠ subLfReg r_ds qTab mScr ∧
      Fin.castAdd (subAuxCount qTab mScr) a ≠ subWReg r_ds qTab mScr :=
  ⟨castAdd_ne_aux a _ le_rfl, castAdd_ne_aux a _ (Nat.le_add_right _ _),
    castAdd_ne_aux a _ (Nat.le_add_right _ _)⟩

private theorem wrapPar_aux_eq {r_ds k_init qTab mScr Lc Lf w : ℕ}
    {initP : Fin k_init → Fin r_ds} {params : Fin k_init → ℕ}
    {x : Data (r_ds + subAuxCount qTab mScr)}
    (hpar : ∀ j, x.regs (Fin.addCases (fun i => Fin.castAdd (subAuxCount qTab mScr) (initP i))
      ![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr] j) =
      Fin.append params ![Lc, Lf, w] j) (b : Fin 3) :
    x.regs (![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr] b) =
      ![Lc, Lf, w] b := by
  have h := hpar (Fin.natAdd k_init b)
  rwa [Fin.addCases_right, Fin.append_right] at h

/-- Lifted initialization parameters avoid the clear registers under `wrapSubroutine`. -/
theorem sub_params_not_clear_wrap {B : Basis} {r_ds k_init qTab mScr : ℕ}
    {P : Cslib.WordRAM.SubroutineCode B r_ds k_init}
    (hnc : ∀ j, P.initParams j ∉ [P.curReg, P.zeroReg, P.oneReg]) (j : Fin (k_init + 3)) :
    Fin.addCases (fun i => Fin.castAdd (subAuxCount qTab mScr) (P.initParams i))
      ![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr] j ∉
      [Fin.castAdd (subAuxCount qTab mScr) P.curReg,
        Fin.castAdd (subAuxCount qTab mScr) P.zeroReg,
        Fin.castAdd (subAuxCount qTab mScr) P.oneReg] := by
  refine Fin.addCases (fun i => by
    simpa only [Fin.addCases_left] using sub_params_not_clear_fw hnc i) (fun b => ?_) j
  obtain ⟨h1, h2, h3⟩ := castAdd_ne_init3 (qTab := qTab) (mScr := mScr) P.curReg
  obtain ⟨z1, z2, z3⟩ := castAdd_ne_init3 (qTab := qTab) (mScr := mScr) P.zeroReg
  obtain ⟨o1, o2, o3⟩ := castAdd_ne_init3 (qTab := qTab) (mScr := mScr) P.oneReg
  have not_mem {u : Fin (r_ds + subAuxCount qTab mScr)}
      (ha : Fin.castAdd (subAuxCount qTab mScr) P.curReg ≠ u)
      (hb : Fin.castAdd (subAuxCount qTab mScr) P.zeroReg ≠ u)
      (hc : Fin.castAdd (subAuxCount qTab mScr) P.oneReg ≠ u) :
      u ∉ [Fin.castAdd (subAuxCount qTab mScr) P.curReg,
        Fin.castAdd (subAuxCount qTab mScr) P.zeroReg,
        Fin.castAdd (subAuxCount qTab mScr) P.oneReg] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl)
    · exact ha rfl
    · exact hb rfl
    · exact hc rfl
  fin_cases b
  · simp only [Fin.addCases_right]
    exact not_mem h1 z1 o1
  · simp only [Fin.addCases_right]
    exact not_mem h2 z2 o2
  · simp only [Fin.addCases_right]
    exact not_mem h3 z3 o3

/-- `allocSpan` simulation for `wrapSubroutine`. -/
theorem sub_span_exec_wrap {F : MixedOpFamily} {r_ds k_init qTab mScr : ℕ}
    (B : BankSpec qTab) (hm7 : 7 ≤ mScr)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (hstd : Code.AllOps Op.IsStandard P.allocSpan) (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg)
    {w base Lc Lf space0 spanTime : ℕ} {params : Fin k_init → ℕ}
    (hw0 : B.w₀ ≤ w)
    (hfit_sp : Fits w (base + (B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf))))
    (hspan : ∀ {x : Data r_ds},
      x.Bounded w → x.regs P.frontierReg = base + B.tableWords Lc Lf →
      (∀ j, x.regs (P.initParams j) = params j) →
      ∃ y, ExecWithin w (capMixedCode Lc Lf P.allocSpan) x y spanTime ∧ y.mem = x.mem ∧
        y.regs P.baseReg = base + B.tableWords Lc Lf ∧
        y.regs P.frontierReg = base + B.tableWords Lc Lf + space0 ∧
        ∀ j, y.regs (P.initParams j) = params j)
    {x : Data (r_ds + subAuxCount qTab mScr)} (hx : x.Bounded w)
    (hfr : x.regs (subFrontierReg r_ds qTab mScr) = base)
    (hpar : ∀ j, x.regs (Fin.addCases (fun i => Fin.castAdd _ (P.initParams i))
      ![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr] j) =
      Fin.append params ![Lc, Lf, w] j) :
    ∃ x₁, ExecWithin w (wrapAllocSpanBody B mScr hm7 P.allocSpan P.frontierReg P.baseReg)
        x x₁ (bankSpanTime qTab + spanTime + 6) ∧
      x₁.mem = x.mem ∧ x₁.regs (subBaseReg r_ds qTab mScr) = base ∧
      x₁.regs (subFrontierReg r_ds qTab mScr) =
        base + (B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf)) ∧
      ∀ j, x₁.regs (Fin.addCases (fun i => Fin.castAdd _ (P.initParams i))
        ![subLcReg r_ds qTab mScr, subLfReg r_ds qTab mScr, subWReg r_ds qTab mScr] j) =
        Fin.append params ![Lc, Lf, w] j := by
  have hLc : x.regs (subLcReg r_ds qTab mScr) = Lc := wrapPar_aux_eq hpar 0
  have hLf : x.regs (subLfReg r_ds qTab mScr) = Lf := wrapPar_aux_eq hpar 1
  have hW : x.regs (subWReg r_ds qTab mScr) = w := wrapPar_aux_eq hpar 2
  have hP (i) : x.regs (Fin.castAdd _ (P.initParams i)) = params i := by
    simpa only [Fin.addCases_left, Fin.append_left] using hpar (Fin.castAdd 3 i)
  obtain ⟨y, hy, hm, hb, hf, hyl, hyf, hyw, hyp⟩ := wrapAllocSpanBody_execWithin B hm7 P hstd
    hpar_fr hw0 hfit_sp hx hfr hLc hLf hP hspan
  refine ⟨y, hy, hm, hb, hf, Fin.addCases (fun i => ?_) (fun b => ?_)⟩
  · simpa only [Fin.addCases_left, Fin.append_left] using hyp i
  · rw [Fin.addCases_right, Fin.append_right]
    fin_cases b
    · exact hyl
    · exact hyf
    · exact hyw.trans hW

private theorem subAux_ne_init3 {r_ds qTab mScr : ℕ}
    (a : Fin (r_ds + subAuxCount qTab mScr)) (ha : r_ds + 2 = a.val ∨ r_ds + 4 = a.val) :
    a ≠ subLcReg r_ds qTab mScr ∧ a ≠ subLfReg r_ds qTab mScr ∧ a ≠ subWReg r_ds qTab mScr :=
  ⟨Fin.ne_of_val_ne (by
      dsimp only [subLcReg]
      omega),
    Fin.ne_of_val_ne (by
      dsimp only [subLfReg]
      omega),
    Fin.ne_of_val_ne (by
      dsimp only [subWReg]
      omega)⟩

/-- `allocSpan` simulation for `wrapSubroutineFullWord`. -/
theorem sub_span_exec_fw {F : MixedOpFamily} {r_ds k_init qTab mScr : ℕ}
    (B : BankSpec qTab) (hm7 : 7 ≤ mScr)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (hstd : Code.AllOps Op.IsStandard P.allocSpan) (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg)
    {w base space0 spanTime : ℕ} {params : Fin k_init → ℕ}
    (hw0 : B.w₀ ≤ w)
    (hfit_sp : Fits w (base + (B.tableWords 0 w + max space0 (B.scrWords 0 w))))
    (hspan : ∀ {x : Data r_ds},
      x.Bounded w → x.regs P.frontierReg = base + B.tableWords 0 w →
      (∀ j, x.regs (P.initParams j) = params j) →
      ∃ y, ExecWithin w (capMixedCode 0 w P.allocSpan) x y spanTime ∧ y.mem = x.mem ∧
        y.regs P.baseReg = base + B.tableWords 0 w ∧
        y.regs P.frontierReg = base + B.tableWords 0 w + space0 ∧
        ∀ j, y.regs (P.initParams j) = params j)
    {x : Data (r_ds + subAuxCount qTab mScr)} (hx : x.Bounded w)
    (hfr : x.regs (subFrontierReg r_ds qTab mScr) = base)
    (hpar : ∀ j, x.regs (Fin.castAdd (subAuxCount qTab mScr) (P.initParams j)) = params j) :
    ∃ x₁, ExecWithin w (.seq (initFullWordParamsCode r_ds qTab mScr)
          (wrapAllocSpanBody B mScr hm7 P.allocSpan P.frontierReg P.baseReg))
        x x₁ (bankSpanTime qTab + spanTime + 9) ∧
      x₁.mem = x.mem ∧ x₁.regs (subBaseReg r_ds qTab mScr) = base ∧
      x₁.regs (subFrontierReg r_ds qTab mScr) =
        base + (B.tableWords 0 w + max space0 (B.scrWords 0 w)) ∧
      ∀ j, x₁.regs (Fin.castAdd (subAuxCount qTab mScr) (P.initParams j)) = params j := by
  obtain ⟨x0, hx0, hm0, h0l, h0f, h0w, h0p⟩ := initFullWordParamsCode_execWithin (r_ds := r_ds)
    (qTab := qTab) (mScr := mScr) (w := w) x
  obtain ⟨hf1, hf2, hf3⟩ := subAux_ne_init3 (subFrontierReg r_ds qTab mScr) (Or.inr rfl)
  have h0fr : x0.regs (subFrontierReg r_ds qTab mScr) = base := (h0p _ hf1 hf2 hf3).trans hfr
  have h0par (j) : x0.regs (Fin.castAdd _ (P.initParams j)) = params j :=
    let ⟨h1, h2, h3⟩ := castAdd_ne_init3 (qTab := qTab) (mScr := mScr) (P.initParams j)
    (h0p _ h1 h2 h3).trans (hpar j)
  obtain ⟨y, hy, hym, hyb, hyf, _, _, _, hyp⟩ := wrapAllocSpanBody_execWithin B hm7 P hstd hpar_fr
    hw0 hfit_sp (hx0.bounded hx) h0fr h0l h0f h0par hspan
  exact ⟨y, (hx0.seq hy).mono (by omega), hym.trans hm0, hyb, hyf, hyp⟩

private theorem sub_initPrefix_step {F : MixedOpFamily} {r_ds k_init qTab mScr : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (hstd : Code.AllOps Op.IsStandard P.allocSpan) (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg)
    {w base Lc Lf space0 spanTime : ℕ} {params : Fin k_init → ℕ}
    {x₁ : Data (r_ds + subAuxCount qTab mScr)}
    (hw0 : B.w₀ ≤ w) (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (hfit_sp : Fits w (base + (B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf))))
    (hx₁ : x₁.Bounded w) (hBase : x₁.regs (subBaseReg r_ds qTab mScr) = base)
    (hFr : x₁.regs (subFrontierReg r_ds qTab mScr) =
      base + (B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf)))
    (hLc : x₁.regs (subLcReg r_ds qTab mScr) = Lc) (hLf : x₁.regs (subLfReg r_ds qTab mScr) = Lf)
    (hW : x₁.regs (subWReg r_ds qTab mScr) = w)
    (hPar : ∀ j, x₁.regs (Fin.castAdd _ (P.initParams j)) = params j)
    (hzero : ∀ a ∈ (Block.mk base (B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf))).footprint,
      x₁.mem a = 0)
    (hspan : ∀ {x : Data r_ds},
      x.Bounded w → x.regs P.frontierReg = base + B.tableWords Lc Lf →
      (∀ j, x.regs (P.initParams j) = params j) →
      ∃ y, ExecWithin w (capMixedCode Lc Lf P.allocSpan) x y spanTime ∧ y.mem = x.mem ∧
        y.regs P.baseReg = base + B.tableWords Lc Lf ∧
        y.regs P.frontierReg = base + B.tableWords Lc Lf + space0 ∧
        ∀ j, y.regs (P.initParams j) = params j) :
    let space' := B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf)
    ∃ y₄, ExecWithin w (wrapInitPrefixBody B mScr hmB P.allocSpan P.frontierReg) x₁
        (embedData (subAuxRegs B mScr base space' w Lc Lf) y₄)
        (B.buildTime Lc Lf + bankSpanTime qTab + spanTime + mScr + 1) ∧
      (B.bank base w Lc Lf).Rep y₄.mem ∧ y₄.Bounded w ∧
      y₄.regs P.baseReg = base + B.tableWords Lc Lf ∧
      y₄.regs P.frontierReg = base + B.tableWords Lc Lf + space0 ∧
      (∀ j, y₄.regs (P.initParams j) = params j) ∧
      (∀ a ∈ (Block.mk (base + B.tableWords Lc Lf) space0).footprint, y₄.mem a = 0) ∧
      Modifies (Block.mk base space').footprint x₁.mem y₄.mem := by
  intro space'
  obtain ⟨y₄, hy₄, hrep, hbd, hb, hf, hp, hzy, hmod⟩ := wrapInitPrefix_execWithin B hmB P hstd
    hpar_fr hw0 hprog hfit_sp hx₁ hBase hFr hLc hLf hW hPar
    (fun a ha1 ha2 => hzero a (Block.mem_footprint.mpr ⟨ha1, ha2⟩)) hspan
  refine ⟨y₄, hy₄, hrep, hbd, hb, hf, hp, fun a ha => ?_, hmod⟩
  rw [Block.mem_footprint, Block.Owns] at ha
  dsimp only at ha
  have := le_max_left space0 (B.scrWords Lc Lf)
  exact hzy a ha.1 (by omega)

/-- Frontier register value after `embedData` into the wrapped register file. -/
theorem subFrontier_embedRegs {r_ds qTab mScr : ℕ} (aux : Fin (subAuxCount qTab mScr) → ℕ)
    (y : Data r_ds) :
    (embedData aux y).regs (subFrontierReg r_ds qTab mScr) =
      aux ⟨4, by
        dsimp only [subAuxCount]
        omega⟩ :=
  embedData_regs_natAdd aux y ⟨4, by
    dsimp only [subAuxCount]
    omega⟩

private theorem sub_det_setup {F : MixedOpFamily} {qTab nScr K₀ aMax w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
    {P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {D : StateTransitionSpec.{u, v, z}} {w base Lc Lf space' prefTime : ℕ}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    {C : WordRAM.StateTransitionImpl (capSubroutine Lc Lf P) D w (base + L.B.tableWords Lc Lf)
      params s₀}
    (hsp : space' = L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf))
    (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank base w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfit_sp : Fits w (base + space'))
    {prefCode : Code .standard (r_ds + subAuxCount qTab mScr)}
    {x₁ : Data (r_ds + subAuxCount qTab mScr)}
    (hpref : ∃ y₄, ExecWithin w prefCode x₁
        (embedData (subAuxRegs L.B mScr base space' w Lc Lf) y₄) prefTime ∧
      (L.B.bank base w Lc Lf).Rep y₄.mem ∧ y₄.Bounded w ∧
      y₄.regs P.baseReg = base + L.B.tableWords Lc Lf ∧
      y₄.regs P.frontierReg = base + L.B.tableWords Lc Lf + C.space ∧
      (∀ j, y₄.regs (P.initParams j) = params j) ∧
      (∀ a ∈ (Block.mk (base + L.B.tableWords Lc Lf) C.space).footprint, y₄.mem a = 0) ∧
      Modifies (Block.mk base space').footprint x₁.mem y₄.mem)
    (hinit : DetInitWritesOutside base (base + L.B.tableWords Lc Lf) C) :
    ∃ y, ExecWithin w (.seq prefCode (compileMixedSubCode hmS L.emitOp P.initSetup)) x₁ y
        (prefTime + max 1 (K₀ + nScr) * C.setupTime) ∧
      y.regs (subFrontierReg r_ds qTab mScr) = base + space' ∧
      (L.B.bank base w Lc Lf).Rep y.mem ∧ y.Bounded w ∧
      (∀ j, y.regs (Fin.natAdd r_ds j) = subAuxRegs L.B mScr base space' w Lc Lf j) ∧
      C.rep s₀ (y.comap (Fin.castAdd _)) ∧
      max 1 (K₀ + nScr) * C.potential (y.comap (Fin.castAdd _)) ≤
        max 1 (K₀ + nScr) * C.initPotential ∧
      Modifies (Block.mk base space').footprint x₁.mem y.mem := by
  obtain ⟨y₄, hy₄, hrep₄, hbd₄, hb₄, hfr₄, hp₄, hz₄, hmod₄⟩ := hpref
  obtain ⟨y, n, ts, hn, ht, hout, hyfr, hyrep, hypot, hymod⟩ := hinit hbd₄ hb₄ hfr₄ hp₄ hz₄
  have hex := compileMixedSubCode_traceExec L hmS haw hok hflc hflf hfit_sp hrep₄ hbd₄ ht hout
  refine ⟨_, (hy₄.seq hex).mono (Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _),
    subFrontier_embedRegs _ y,
    bank_rep_preserves_outside hrep₄ (fun a ha1 ha2 => hymod a fun hf => by
      simp only [Block.mem_footprint, Block.Owns] at hf
      omega),
    subAuxRegs_bounded hok hflc hflf hfit_sp (C.bounded hyrep),
    embedData_regs_natAdd _ y,
    by
      rw [comap_embedData]
      exact hyrep,
    by
      rw [comap_embedData]
      exact Nat.mul_le_mul_left _ hypot,
    fun a ha => (hymod a fun hf => ha (aux_mem_footprint_sub (by
      rw [hsp]
      exact Nat.add_le_add_left (le_max_left _ _) _) hf)).trans (hmod₄ a ha)⟩

private theorem sub_rand_setup {F : MixedOpFamily} {qTab nScr K₀ aMax w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
    {P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {D : StateTransitionSpec.{u, v, z}} {w base Lc Lf space' prefTime : ℕ}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    {C : Randomized.StateTransitionImpl (capSubroutine Lc Lf P) D w
      (base + L.B.tableWords Lc Lf) params s₀}
    (hsp : space' = L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf))
    (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank base w Lc Lf).Ok w) (hflc : Fits w Lc) (hflf : Fits w Lf)
    (hfit_sp : Fits w (base + space'))
    {prefCode : Code .standard (r_ds + subAuxCount qTab mScr)}
    {x₁ : Data (r_ds + subAuxCount qTab mScr)}
    (hpref : ∃ y₄, ExecWithin w prefCode x₁
        (embedData (subAuxRegs L.B mScr base space' w Lc Lf) y₄) prefTime ∧
      (L.B.bank base w Lc Lf).Rep y₄.mem ∧ y₄.Bounded w ∧
      y₄.regs P.baseReg = base + L.B.tableWords Lc Lf ∧
      y₄.regs P.frontierReg = base + L.B.tableWords Lc Lf + C.space ∧
      (∀ j, y₄.regs (P.initParams j) = params j) ∧
      (∀ a ∈ (Block.mk (base + L.B.tableWords Lc Lf) C.space).footprint, y₄.mem a = 0) ∧
      Modifies (Block.mk base space').footprint x₁.mem y₄.mem)
    (hinit : RandInitWritesOutside base (base + L.B.tableWords Lc Lf) C) :
    ∃ ν₀ : PMF (C.Seed × Data (r_ds + subAuxCount qTab mScr)),
      ExecCodeDist w (.seq prefCode (compileMixedSubCode hmS L.emitOp P.initSetup)) x₁
          (ν₀.map Prod.snd) (prefTime + max 1 (K₀ + nScr) * C.setupTime) ∧
        (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
        ∀ p ∈ ν₀.support,
          p.2.regs (subFrontierReg r_ds qTab mScr) = base + space' ∧
          (L.B.bank base w Lc Lf).Rep p.2.mem ∧ p.2.Bounded w ∧
          (∀ j, p.2.regs (Fin.natAdd r_ds j) = subAuxRegs L.B mScr base space' w Lc Lf j) ∧
          C.rep p.1 s₀ (p.2.comap (Fin.castAdd _)) ∧
          max 1 (K₀ + nScr) * C.potential p.1 (p.2.comap (Fin.castAdd _)) ≤
            max 1 (K₀ + nScr) * C.initPotential ∧
          Modifies (Block.mk base space').footprint x₁.mem p.2.mem := by
  let aux := subAuxRegs L.B mScr base space' w Lc Lf
  obtain ⟨y₄, hy₄, hrep₄, hbd₄, hb₄, hfr₄, hp₄, hz₄, hmod₄⟩ := hpref
  obtain ⟨ν₀, hdist, hseed, hp₀⟩ := hinit hbd₄ hb₄ hfr₄ hp₄ hz₄
  obtain ⟨hc_dist, hsupp⟩ := compileMixedSubCode_execCodeDistAvoid L hmS haw hok
    hflc hflf hfit_sp hrep₄ hbd₄ hdist
  have hseq := ((ExecCodeDist.of_execWithin hy₄).seq_pure hc_dist).congr_dist
    (μ' := (ν₀.map (Prod.map id (embedData aux))).map Prod.snd)
    (by
      simp only [PMF.map_comp, Function.comp_def]
      rfl) le_rfl
  refine ⟨ν₀.map (Prod.map id (embedData aux)), hseq, fun θ => by
      have h := hseed θ
      rw [PMF.map_comp]
      exact h, ?_⟩
  rintro p hp
  rcases (PMF.mem_support_map_iff _ _ _).mp hp with ⟨⟨θ, y⟩, hmem, rfl⟩
  obtain ⟨_, hyrep, hypot, hymod⟩ := hp₀ (θ, y) hmem
  obtain ⟨hrepY, hbdY⟩ := hsupp y ((PMF.mem_support_map_iff _ _ _).2 ⟨(θ, y), hmem, rfl⟩)
  exact ⟨subFrontier_embedRegs aux y, hrepY, subAuxRegs_bounded hok hflc hflf hfit_sp hbdY,
    embedData_regs_natAdd aux y,
    by
      dsimp only [Prod.map]
      rw [comap_embedData]
      exact hyrep,
    by
      dsimp only [Prod.map]
      rw [comap_embedData]
      exact Nat.mul_le_mul_left _ hypot,
    fun a ha => (hymod a fun hf => ha (aux_mem_footprint_sub (by
      rw [hsp]
      exact Nat.add_le_add_left (le_max_left _ _) _) hf)).trans (hmod₄ a ha)⟩

private theorem sub_rand_step {F : MixedOpFamily} {qTab nScr K₀ aMax w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
    {P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {D : StateTransitionSpec.{u, v, z}} {w base Lc Lf space' : ℕ}
    {params : Fin k_init → ℕ} {s₀ : D.State}
    (C : Randomized.StateTransitionImpl (capSubroutine Lc Lf P) D w
      (base + L.B.tableWords Lc Lf) params s₀)
    (hsp : space' = L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf))
    (haw : max (aMax * Lf) w₀ ≤ w)
    (hok : (L.B.bank base w Lc Lf).Ok w) (hflf : Fits w Lf)
    (hfit_sp : Fits w (base + space'))
    (hstep_w : RandStepWritesOutside base (base + L.B.tableWords Lc Lf) C) :
    let aux := subAuxRegs L.B mScr base space' w Lc Lf
    let K := max 1 (K₀ + nScr)
    ∀ (o : D.Op) (ν : PMF (CoupledState C.Seed D.State (Data (r_ds + subAuxCount qTab mScr)))),
      (C.singleState → ∃ s, ∀ t ∈ ν.support, t.state = s) →
      (∀ θ, (ν.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw θ) →
      (∀ t ∈ ν.support, D.valid t.state o ∧
        ((L.B.bank base w Lc Lf).Rep t.data.mem ∧ t.data.Bounded w ∧
          (∀ j, t.data.regs (Fin.natAdd r_ds j) = aux j) ∧
          C.rep t.seed t.state (t.data.comap (Fin.castAdd _))) ∧
        C.argMatch o (t.data.regs ∘ Fin.castAdd _)) →
      ∃ (μ_step : CoupledState C.Seed D.State (Data (r_ds + subAuxCount qTab mScr)) →
          PMF (CoupledState C.Seed D.State (Data (r_ds + subAuxCount qTab mScr))))
        (T_step : CoupledState C.Seed D.State (Data (r_ds + subAuxCount qTab mScr)) → ℝ≥0∞),
        (∀ t ∈ ν.support,
          ExecCodeDist w (compileMixedSubCode hmS L.emitOp P.code) t.data
            ((μ_step t).map CoupledState.data) (T_step t) ∧
          ∀ q ∈ (μ_step t).support, ∃ a : D.Result o,
            D.step t.state o q.state a ∧
            C.decode o (q.data.regs ∘ Fin.castAdd _) = some a ∧
            ((L.B.bank base w Lc Lf).Rep q.data.mem ∧ q.data.Bounded w ∧
              (∀ j, q.data.regs (Fin.natAdd r_ds j) = aux j) ∧
              C.rep q.seed q.state (q.data.comap (Fin.castAdd _))) ∧
            Modifies (Block.mk base space').footprint t.data.mem q.data.mem) ∧
        (∀ θ', ((ν.bind μ_step).map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw θ') ∧
        (C.singleState → ∃ s', ∀ q ∈ (ν.bind μ_step).support, q.state = s') ∧
        (∑' t, ν t * (T_step t + ∑' q, μ_step t q *
            ((K * C.potential q.seed (q.data.comap (Fin.castAdd _)) : ℕ) : ℝ≥0∞))) ≤
          ∑' t, ν t * (((K * C.charge t.state o : ℕ) : ℝ≥0∞) +
            ((K * C.potential t.seed (t.data.comap (Fin.castAdd _)) : ℕ) : ℝ≥0∞)) := by
  intro aux K o ν hss hseed hsupp
  let proj (t : CoupledState C.Seed D.State (Data (r_ds + subAuxCount qTab mScr))) :
      CoupledState C.Seed D.State (Data r_ds) := ⟨t.seed, t.state, t.data.comap (Fin.castAdd _)⟩
  let emb (q : CoupledState C.Seed D.State (Data r_ds)) :
      CoupledState C.Seed D.State (Data (r_ds + subAuxCount qTab mScr)) :=
    ⟨q.seed, q.state, embedData aux q.data⟩
  obtain ⟨μ_step, T_step, hstep, hseed', hss', hamort⟩ := hstep_w o (ν.map proj)
    (fun hs => let ⟨s, hs⟩ := hss hs
      ⟨s, fun _ ht =>
        let ⟨u, hu, he⟩ := (PMF.mem_support_map_iff ..).mp ht
        he ▸ hs u hu⟩)
    (by simpa only [PMF.map_comp, Function.comp_def] using hseed)
    (fun _ ht => by
      obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
      obtain ⟨hv, ⟨_, _, _, hrepC⟩, harg⟩ := hsupp u hu
      exact ⟨hv, hrepC, harg⟩)
  refine ⟨fun t => (μ_step (proj t)).map emb, fun t => (K : ℝ≥0∞) * T_step (proj t),
    fun t ht => ?_,
    fun θ' => by simpa only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
      using hseed' θ',
    fun hs => let ⟨s', hs'⟩ := hss' hs
      ⟨s', fun q hq => by
        supp_cases hq with ⟨t, ht, hqt⟩
        rcases hqt with ⟨q0, hq0, rfl⟩
        exact hs' q0 ((PMF.mem_support_bind_iff _ _ _).mpr
          ⟨proj t, (PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩, hq0⟩)⟩, ?_⟩
  · obtain ⟨hdist, hq⟩ := hstep (proj t) ((PMF.mem_support_map_iff ..).mpr ⟨t, ht, rfl⟩)
    obtain ⟨_, ⟨hrepB, hbd_t, haux, hrepC⟩, _⟩ := hsupp t ht
    have hteq : t.data = embedData aux (proj t).data := embedData_eq_of aux haux
    obtain ⟨hc_dist, hsupp_d⟩ := compileMixedSubCode_execCodeDistAvoid L hmS haw hok
      (fits_lc_of_aux hbd_t haux) hflf hfit_sp (x := (proj t).data) hrepB (C.bounded hrepC) hdist
    refine ⟨by simpa only [hteq, emb, PMF.map_comp, Function.comp_def] using hc_dist,
      fun q hqm => ?_⟩
    rcases (PMF.mem_support_map_iff ..).mp hqm with ⟨q0, hq0, rfl⟩
    obtain ⟨a, ha, hdec, hrepq, hmodq⟩ := hq q0 hq0
    obtain ⟨hrepY, hbdY⟩ := hsupp_d q0.data ((PMF.mem_support_map_iff ..).mpr ⟨q0, hq0, rfl⟩)
    exact ⟨a, ha, by simpa only [emb, embedData_regs_castAdd, Function.comp_def] using hdec,
      ⟨hrepY, subAuxRegs_bounded hok (fits_lc_of_aux hbd_t haux) hflf hfit_sp hbdY,
        embedData_regs_natAdd aux q0.data, comap_embedData .. ▸ hrepq⟩,
      fun addr hfa => hteq ▸ hmodq addr fun hf =>
        hfa (aux_mem_footprint_sub (hsp ▸ Nat.add_le_add_left (le_max_left _ _) _) hf)⟩
  · have h_sum (t) : ∑' q, ((μ_step (proj t)).map emb) q *
          ((K * C.potential q.seed (q.data.comap (Fin.castAdd _)) : ℕ) : ℝ≥0∞) =
        (K : ℝ≥0∞) * ∑' q, μ_step (proj t) q * (C.potential q.seed q.data : ℝ≥0∞) := by
      rw [Cslib.Probability.PMF.tsum_map_mul, ← ENNReal.tsum_mul_left]
      exact tsum_congr fun q => by
        simp only [emb, comap_embedData, Nat.cast_mul, mul_left_comm]
    rw [tsum_congr (fun t => by
        rw [mul_add, h_sum t, ← mul_add (ν t), ← mul_add (K : ℝ≥0∞), mul_left_comm]),
      ENNReal.tsum_mul_left, ← Cslib.Probability.PMF.tsum_map_mul ν proj
        (fun t_ds => T_step t_ds + ∑' q, μ_step t_ds q * (C.potential q.seed q.data : ℝ≥0∞))]
    refine (mul_le_mul_of_nonneg_left hamort (by positivity)).trans_eq ?_
    rw [Cslib.Probability.PMF.tsum_map_mul ν proj
      (fun t_ds => (C.charge t_ds.state o : ℝ≥0∞) + (C.potential t_ds.seed t_ds.data : ℝ≥0∞)),
      ← ENNReal.tsum_mul_left]
    exact tsum_congr fun t => by simp only [proj, Nat.cast_mul, mul_add, mul_left_comm]

private theorem fit_table_space {qTab : ℕ} (B : BankSpec qTab) {w base space0 Lc Lf : ℕ}
    (h : Fits w (base + space0 + B.extraWords Lc Lf)) :
    Fits w (base + (B.tableWords Lc Lf + max space0 (B.scrWords Lc Lf))) := by
  refine h.of_le ?_
  dsimp only [BankSpec.extraWords]
  omega

private theorem sub_input_castAdd {r_ds qTab mScr : ℕ} {input : Fin r_ds → Bool}
    {input' : Fin (r_ds + subAuxCount qTab mScr) → Bool}
    (h : input' = Fin.addCases input (fun _ => false)) {i : Fin r_ds} (hi : input i = false) :
    input' (Fin.castAdd (subAuxCount qTab mScr) i) = false := by
  rw [h]
  dsimp only
  rw [Fin.addCases_left]
  exact hi

private theorem elimMixed_det_core {F : MixedOpFamily} {qTab nScr K₀ aMax w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    {k' : ℕ} (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k')
    (hfr_eq : P'.frontierReg = subFrontierReg r_ds qTab mScr)
    (hb_eq : P'.baseReg = subBaseReg r_ds qTab mScr) (hcur_eq : P'.curReg = Fin.castAdd _ P.curReg)
    (hzero_eq : P'.zeroReg = Fin.castAdd _ P.zeroReg) (hone_eq : P'.oneReg = Fin.castAdd _ P.oneReg)
    (hinc_eq : P'.incCur = Op.bin .add (Fin.castAdd _ P.curReg) (Fin.castAdd _ P.curReg)
      (Fin.castAdd _ P.oneReg))
    (hin_eq : P'.input = Fin.addCases P.input (fun _ => false))
    (hc_eq : P'.code = compileMixedSubCode hmS L.emitOp P.code)
    {D : StateTransitionSpec.{u, v, z}} {w base Lc Lf spanTime' setupTime' : ℕ}
    {params : Fin k_init → ℕ} {params' : Fin k' → ℕ} {s₀ : D.State}
    (C : WordRAM.StateTransitionImpl (capSubroutine Lc Lf P) D w (base + L.B.tableWords Lc Lf)
      params s₀)
    (haw : max (aMax * Lf) w₀ ≤ w)
    (hcap_all : ∀ t, L.B.cMax * (L.B.cap Lc Lf t + 1) ≤ w) (hflf : Fits w Lf)
    (hfit_sp : Fits w (base + C.space + L.B.extraWords Lc Lf))
    (hpar_nc : ∀ j, P'.initParams j ∉ [P'.curReg, P'.zeroReg, P'.oneReg])
    (hspan' : ∀ {x : Data (r_ds + subAuxCount qTab mScr)},
      x.Bounded w → x.regs P'.frontierReg = base → (∀ j, x.regs (P'.initParams j) = params' j) →
      ∃ x₁, ExecWithin w P'.allocSpan x x₁ spanTime' ∧ x₁.mem = x.mem ∧
        x₁.regs P'.baseReg = base ∧
        x₁.regs P'.frontierReg = base + (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf)) ∧
        ∀ j, x₁.regs (P'.initParams j) = params' j)
    (hsetup' : ∀ {x₁ : Data (r_ds + subAuxCount qTab mScr)},
      x₁.Bounded w → x₁.regs P'.baseReg = base →
      x₁.regs P'.frontierReg = base + (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf)) →
      (∀ j, x₁.regs (P'.initParams j) = params' j) →
      (∀ a ∈ (Block.mk base (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf))).footprint,
        x₁.mem a = 0) →
      ∃ y, ExecWithin w P'.initSetup x₁ y setupTime' ∧
        y.regs P'.frontierReg = base + (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf)) ∧
        (L.B.bank base w Lc Lf).Rep y.mem ∧ y.Bounded w ∧
        (∀ j, y.regs (Fin.natAdd r_ds j) =
          subAuxRegs L.B mScr base (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf))
            w Lc Lf j) ∧
        C.rep s₀ (y.comap (Fin.castAdd _)) ∧
        max 1 (K₀ + nScr) * C.potential (y.comap (Fin.castAdd _)) ≤
          max 1 (K₀ + nScr) * C.initPotential ∧
        Modifies (Block.mk base (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf))).footprint
          x₁.mem y.mem)
    (hstep_w : DetStepWritesOutside base (base + L.B.tableWords Lc Lf) C) :
    ∃ C' : WordRAM.StateTransitionImpl P' D w base params' s₀,
      C'.space ≤ C.space + L.B.extraWords Lc Lf ∧ C'.spanTime = spanTime' ∧
      C'.setupTime = setupTime' ∧ C'.initPotential = max 1 (K₀ + nScr) * C.initPotential ∧
      (∀ s o, C'.charge s o = max 1 (K₀ + nScr) * C.charge s o) ∧
      C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd (subAuxCount qTab mScr))) ∧
      C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd (subAuxCount qTab mScr))) ∧
      ∀ z, C'.potential z =
        max 1 (K₀ + nScr) * C.potential (z.comap (Fin.castAdd (subAuxCount qTab mScr))) := by
  let rAux := subAuxCount qTab mScr
  let space' := L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf)
  let aux := subAuxRegs L.B mScr base space' w Lc Lf
  let K := max 1 (K₀ + nScr)
  have hfit_sp' : Fits w (base + space') := fit_table_space L.B hfit_sp
  have hok := L.B.bank_ok base w Lc Lf (by fits) hcap_all
  refine ⟨{
    space := space', spanTime := spanTime', setupTime := setupTime'
    initPotential := K * C.initPotential, charge := fun s o => K * C.charge s o
    rep := fun s z => (L.B.bank base w Lc Lf).Rep z.mem ∧ z.Bounded w ∧
      (∀ j, z.regs (Fin.natAdd r_ds j) = aux j) ∧ C.rep s (z.comap (Fin.castAdd rAux))
    potential := fun z => K * C.potential (z.comap (Fin.castAdd rAux))
    encode := fun o => Fin.addCases (C.encode o) (fun _ => 0)
    argMatch := fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)
    decode := fun o regs => C.decode o (regs ∘ Fin.castAdd rAux), bounded := fun ⟨_, hz, _, _⟩ => hz
    arguments_fit := fun o hv i hi =>
      sub_arguments_fit C.arguments_fit o hv i (by simpa only [hin_eq, capSubroutine] using hi)
    encode_matches := fun o regs =>
      hin_eq ▸ sub_encode_matches P.input C.encode C.argMatch C.encode_matches o regs
    rep_supported := fun hreg hmem hz' ⟨hrepB, _, haux, hrepC⟩ =>
      sub_rep_supported L.B mScr P.input (C.rep _) (fun hr hm hb h => C.rep_supported hr hm hb h)
        (L.B.scrWords Lc Lf) rfl
        (fun i hi => hreg i (by simpa only [hin_eq, capSubroutine] using hi))
        hmem hz' hrepB haux hrepC
    potential_supported := fun hreg hmem ⟨_, _, _, hrepC⟩ => congrArg (K * ·) (C.potential_supported
      (fun i hi => hreg (Fin.castAdd rAux i) (sub_input_castAdd hin_eq hi))
      (fun a ha => hmem a (aux_mem_footprint_sub (Nat.add_le_add_left (le_max_left _ _) _) ha))
      hrepC)
    clear_nodup := hcur_eq ▸ hzero_eq ▸ hone_eq ▸ hb_eq ▸ hfr_eq ▸ sub_clear_nodup C.clear_nodup
    params_not_clear := hpar_nc
    incCur_eval := sub_incCur_eval P.curReg P.oneReg hinc_eq hcur_eq hone_eq
    span_exec := hspan'
    setup_exec := fun hx₁ hb hfr hpar hz =>
      let ⟨y, hy, h1, h2, h3, h4, h5, h6, h7⟩ := hsetup' hx₁ hb hfr hpar hz
      ⟨y, hy, h1, ⟨h2, h3, h4, h5⟩, h6, h7⟩
    step_exec := fun {s z} o ⟨hrepB, hz, haux, hrepC⟩ hv harg => by
      obtain ⟨y, s', a, n, ts, ht, hout, hstep, hdec, hrepY, hmodY, hpot⟩ := hstep_w o hrepC hv harg
      have hzeq : z = embedData aux (z.comap (Fin.castAdd rAux)) := embedData_eq_of aux haux
      obtain ⟨m, hm, hexm⟩ := compileMixedSubCode_traceExec L hmS haw hok
        (fits_lc_of_aux hz haux) hflf hfit_sp' (x := z.comap (Fin.castAdd rAux)) hrepB
        (hz.comap _) ht hout
      refine ⟨embedData aux y, s', a, m, hc_eq ▸ hzeq ▸ hexm, hstep,
        by simpa only [show (embedData aux y).regs ∘ Fin.castAdd rAux = y.regs from
          funext (embedData_regs_castAdd aux y)] using hdec,
        ⟨bank_rep_preserves_outside hrepB (fun addr ha1 ha2 => hmodY addr fun hf => by
            simp only [Block.mem_footprint, Block.Owns] at hf
            omega),
          subAuxRegs_bounded hok (fits_lc_of_aux hz haux) hflf hfit_sp' (C.bounded hrepY),
          embedData_regs_natAdd aux y, comap_embedData .. ▸ hrepY⟩,
        fun addr ha => hzeq ▸ hmodY addr fun hf =>
          ha (aux_mem_footprint_sub (Nat.add_le_add_left (le_max_left _ _) _) hf), ?_⟩
      exact comap_embedData .. ▸ (Nat.add_le_add_right hm _).trans
        ((Nat.mul_add K n _).symm.trans_le
          ((Nat.mul_le_mul_left K hpot).trans_eq (Nat.mul_add K _ _))) },
    (Nat.add_le_add_left (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) _).trans_eq
      (Nat.add_left_comm _ _ _),
    rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ => rfl⟩

private theorem elimMixed_rand_core {F : MixedOpFamily} {qTab nScr K₀ aMax w₀ r_ds k_init : ℕ}
    (L : MixedSubLower F qTab nScr K₀ aMax w₀) (mScr : ℕ) (hmS : nScr ≤ mScr)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    {k' : ℕ} (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + subAuxCount qTab mScr) k')
    (hfr_eq : P'.frontierReg = subFrontierReg r_ds qTab mScr)
    (hb_eq : P'.baseReg = subBaseReg r_ds qTab mScr) (hcur_eq : P'.curReg = Fin.castAdd _ P.curReg)
    (hzero_eq : P'.zeroReg = Fin.castAdd _ P.zeroReg) (hone_eq : P'.oneReg = Fin.castAdd _ P.oneReg)
    (hinc_eq : P'.incCur = Op.bin .add (Fin.castAdd _ P.curReg) (Fin.castAdd _ P.curReg)
      (Fin.castAdd _ P.oneReg))
    (hin_eq : P'.input = Fin.addCases P.input (fun _ => false))
    (hc_eq : P'.code = compileMixedSubCode hmS L.emitOp P.code)
    {D : StateTransitionSpec.{u, v, z}} {w base Lc Lf spanTime' : ℕ} {setupTime' : ℝ≥0∞}
    {params : Fin k_init → ℕ} {params' : Fin k' → ℕ} {s₀ : D.State}
    (C : Randomized.StateTransitionImpl (capSubroutine Lc Lf P) D w
      (base + L.B.tableWords Lc Lf) params s₀)
    (haw : max (aMax * Lf) w₀ ≤ w)
    (hcap_all : ∀ t, L.B.cMax * (L.B.cap Lc Lf t + 1) ≤ w) (hflf : Fits w Lf)
    (hfit_sp : Fits w (base + C.space + L.B.extraWords Lc Lf))
    (hpar_nc : ∀ j, P'.initParams j ∉ [P'.curReg, P'.zeroReg, P'.oneReg])
    (hspan' : ∀ {x : Data (r_ds + subAuxCount qTab mScr)},
      x.Bounded w → x.regs P'.frontierReg = base → (∀ j, x.regs (P'.initParams j) = params' j) →
      ∃ x₁, ExecWithin w P'.allocSpan x x₁ spanTime' ∧ x₁.mem = x.mem ∧
        x₁.regs P'.baseReg = base ∧
        x₁.regs P'.frontierReg = base + (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf)) ∧
        ∀ j, x₁.regs (P'.initParams j) = params' j)
    (hsetup' : ∀ {x₁ : Data (r_ds + subAuxCount qTab mScr)},
      x₁.Bounded w → x₁.regs P'.baseReg = base →
      x₁.regs P'.frontierReg = base + (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf)) →
      (∀ j, x₁.regs (P'.initParams j) = params' j) →
      (∀ a ∈ (Block.mk base (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf))).footprint,
        x₁.mem a = 0) →
      ∃ ν₀ : PMF (C.Seed × Data (r_ds + subAuxCount qTab mScr)),
        ExecCodeDist w P'.initSetup x₁ (ν₀.map Prod.snd) setupTime' ∧
        (∀ θ, (ν₀.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw θ) ∧
        ∀ p ∈ ν₀.support,
          p.2.regs P'.frontierReg =
            base + (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf)) ∧
          (L.B.bank base w Lc Lf).Rep p.2.mem ∧ p.2.Bounded w ∧
          (∀ j, p.2.regs (Fin.natAdd r_ds j) =
            subAuxRegs L.B mScr base (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf))
              w Lc Lf j) ∧
          C.rep p.1 s₀ (p.2.comap (Fin.castAdd _)) ∧
          max 1 (K₀ + nScr) * C.potential p.1 (p.2.comap (Fin.castAdd _)) ≤
            max 1 (K₀ + nScr) * C.initPotential ∧
          Modifies
            (Block.mk base (L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf))).footprint
            x₁.mem p.2.mem)
    (hstep_w : RandStepWritesOutside base (base + L.B.tableWords Lc Lf) C) :
    ∃ C' : Randomized.StateTransitionImpl P' D w base params' s₀,
      C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
      C'.singleState = C.singleState ∧ C'.space ≤ C.space + L.B.extraWords Lc Lf ∧
      C'.spanTime = spanTime' ∧ C'.setupTime = setupTime' ∧
      C'.initPotential = max 1 (K₀ + nScr) * C.initPotential ∧
      (∀ s o, C'.charge s o = max 1 (K₀ + nScr) * C.charge s o) ∧
      C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd (subAuxCount qTab mScr))) ∧
      C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd (subAuxCount qTab mScr))) ∧
      HEq C'.potential (fun θ (z : Data (r_ds + subAuxCount qTab mScr)) =>
        max 1 (K₀ + nScr) * C.potential θ (z.comap (Fin.castAdd (subAuxCount qTab mScr)))) := by
  let rAux := subAuxCount qTab mScr
  let space' := L.B.tableWords Lc Lf + max C.space (L.B.scrWords Lc Lf)
  let K := max 1 (K₀ + nScr)
  have hfit_sp' : Fits w (base + space') := fit_table_space L.B hfit_sp
  have hok := L.B.bank_ok base w Lc Lf (by fits) hcap_all
  exact ⟨{
    Seed := C.Seed, seedLaw := C.seedLaw, seedSlack := C.seedSlack
    seedSlack_ne_top := C.seedSlack_ne_top, singleState := C.singleState
    space := space', spanTime := spanTime', setupTime := setupTime'
    initPotential := K * C.initPotential, charge := fun s o => K * C.charge s o
    rep := fun θ s z => (L.B.bank base w Lc Lf).Rep z.mem ∧ z.Bounded w ∧
      (∀ j, z.regs (Fin.natAdd r_ds j) = subAuxRegs L.B mScr base space' w Lc Lf j) ∧
      C.rep θ s (z.comap (Fin.castAdd rAux))
    potential := fun θ z => K * C.potential θ (z.comap (Fin.castAdd rAux))
    encode := fun o => Fin.addCases (C.encode o) (fun _ => 0)
    argMatch := fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)
    decode := fun o regs => C.decode o (regs ∘ Fin.castAdd rAux), bounded := fun ⟨_, hz, _, _⟩ => hz
    arguments_fit := fun o hv i hi =>
      sub_arguments_fit C.arguments_fit o hv i (by simpa only [hin_eq, capSubroutine] using hi)
    encode_matches := fun o regs =>
      hin_eq ▸ sub_encode_matches P.input C.encode C.argMatch C.encode_matches o regs
    rep_supported := fun hreg hmem hz' ⟨hrepB, _, haux, hrepC⟩ =>
      sub_rep_supported L.B mScr P.input (C.rep _ _) (fun hr hm hb h => C.rep_supported hr hm hb h)
        (L.B.scrWords Lc Lf) rfl
        (fun i hi => hreg i (by simpa only [hin_eq, capSubroutine] using hi))
        hmem hz' hrepB haux hrepC
    potential_supported := fun hreg hmem ⟨_, _, _, hrepC⟩ => congrArg (K * ·) (C.potential_supported
      (fun i hi => hreg (Fin.castAdd rAux i) (sub_input_castAdd hin_eq hi))
      (fun a ha => hmem a (aux_mem_footprint_sub (Nat.add_le_add_left (le_max_left _ _) _) ha))
      hrepC)
    clear_nodup := hcur_eq ▸ hzero_eq ▸ hone_eq ▸ hb_eq ▸ hfr_eq ▸ sub_clear_nodup C.clear_nodup
    params_not_clear := hpar_nc, incCur_eval := sub_incCur_eval P.curReg P.oneReg hinc_eq hcur_eq
      hone_eq, span_exec := hspan'
    setup_exec := fun hx₁ hb hfr hpar hz => let ⟨ν₀, hd, hs, hp⟩ := hsetup' hx₁ hb hfr hpar hz
      ⟨ν₀, hd, hs, fun p hm => let ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp p hm
        ⟨h1, ⟨h2, h3, h4, h5⟩, h6, h7⟩⟩
    step_exec := hc_eq ▸ sub_rand_step L mScr hmS C rfl haw hok hflf hfit_sp' hstep_w },
    rfl, HEq.rfl, rfl, rfl, (Nat.add_le_add_left
      (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) _).trans_eq (Nat.add_left_comm _ _ _),
    rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl, HEq.rfl⟩

/-- Lowering context construction for fixed-capacity `(Lc, Lf)` table elimination. -/
theorem exists_mixed_lower_ctx (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (qTab nScr K₀ aMax cMax w₀ : ℕ) (L : MixedSubLower F qTab nScr K₀ aMax w₀)
      (mScr C_bd wMin : ℕ) (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr),
      (¬P.allocSpan.ReadsWidth →
        ¬(wrapSubroutine L.B mScr hmB hmS L.emitOp P).allocSpan.ReadsWidth) ∧
      (¬P.allocSpan.ReadsWidth → ¬P.initSetup.ReadsWidth →
        ¬(wrapSubroutine L.B mScr hmB hmS L.emitOp P).initSetup.ReadsWidth) ∧
      (¬P.code.ReadsWidth →
        ¬(wrapSubroutine L.B mScr hmB hmS L.emitOp P).code.ReadsWidth) ∧
      (∀ Lc Lf, L.B.tableWords Lc Lf ≤ L.B.extraWords Lc Lf ∧
        ((L.B.extraWords Lc Lf : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 4 : ℕ) : ℝ) ≤
          (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {w Lf : ℕ}, max (aMax * Lf) wMin ≤ w →
        max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧
          (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w Lf := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C_bd, wMin, hmB, hmS, hbd, hpar⟩ :=
    exists_mixed_lower F hε 4
  obtain ⟨hnw1, hnw2, hnw3⟩ := wrap_not_readsWidth L.B hmB hmS L.hnw P
  refine ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C_bd, wMin, hmB, hmS,
    hnw1, hnw2, hnw3, hbd, fun haw => ?_⟩
  obtain ⟨haw', hw0B, hprog, hLf⟩ := hpar haw
  exact ⟨haw', hw0B, hprog, hLf.trans_lt Nat.lt_two_pow_self⟩

/-- Prefix initialization certificate for `wrapSubroutine`. -/
theorem mixed_wrap_initPrefix {F : MixedOpFamily} {qTab nScr K₀ aMax w₀
    r_ds k_init mScr : ℕ} (L : MixedSubLower F qTab nScr K₀ aMax w₀)
    (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan) (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg)
    {w base Lc Lf space0 spanTime : ℕ} {params : Fin k_init → ℕ}
    {x₁ : Data (r_ds + subAuxCount qTab mScr)}
    (hw0 : L.B.w₀ ≤ w) (hprog : ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (hfit_sp : Fits w (base + (L.B.tableWords Lc Lf + max space0 (L.B.scrWords Lc Lf))))
    (hx₁ : x₁.Bounded w)
    (hb : x₁.regs (wrapSubroutine L.B mScr hmB hmS L.emitOp P).baseReg = base)
    (hfr : x₁.regs (wrapSubroutine L.B mScr hmB hmS L.emitOp P).frontierReg =
      base + (L.B.tableWords Lc Lf + max space0 (L.B.scrWords Lc Lf)))
    (hpar : ∀ j, x₁.regs ((wrapSubroutine L.B mScr hmB hmS L.emitOp P).initParams j) =
      Fin.append params ![Lc, Lf, w] j)
    (hz : ∀ a ∈ (Block.mk base (L.B.tableWords Lc Lf + max space0 (L.B.scrWords Lc Lf))).footprint,
      x₁.mem a = 0)
    (hspan : ∀ {x : Data r_ds},
      x.Bounded w → x.regs P.frontierReg = base + L.B.tableWords Lc Lf →
      (∀ j, x.regs (P.initParams j) = params j) →
      ∃ y, ExecWithin w (capMixedCode Lc Lf P.allocSpan) x y spanTime ∧ y.mem = x.mem ∧
        y.regs P.baseReg = base + L.B.tableWords Lc Lf ∧
        y.regs P.frontierReg = base + L.B.tableWords Lc Lf + space0 ∧
        ∀ j, y.regs (P.initParams j) = params j) :
    let space' := L.B.tableWords Lc Lf + max space0 (L.B.scrWords Lc Lf)
    ∃ y₄, ExecWithin w (wrapInitPrefixBody L.B mScr hmB P.allocSpan P.frontierReg) x₁
        (embedData (subAuxRegs L.B mScr base space' w Lc Lf) y₄)
        (L.B.buildTime Lc Lf + bankSpanTime qTab + spanTime + mScr + 1) ∧
      (L.B.bank base w Lc Lf).Rep y₄.mem ∧ y₄.Bounded w ∧
      y₄.regs P.baseReg = base + L.B.tableWords Lc Lf ∧
      y₄.regs P.frontierReg = base + L.B.tableWords Lc Lf + space0 ∧
      (∀ j, y₄.regs (P.initParams j) = params j) ∧
      (∀ a ∈ (Block.mk (base + L.B.tableWords Lc Lf) space0).footprint, y₄.mem a = 0) ∧
      Modifies (Block.mk base space').footprint x₁.mem y₄.mem :=
  sub_initPrefix_step L.B hmB P halloc hpar_fr hw0 hprog hfit_sp hx₁ hb hfr
    (wrapPar_aux_eq hpar 0) (wrapPar_aux_eq hpar 1) (wrapPar_aux_eq hpar 2)
    (fun j => by
      simpa only [wrapSubroutine, Fin.addCases_left, Fin.append_left] using hpar (Fin.castAdd 3 j))
    hz hspan

/-- Lowering context construction for full-word `L = w` table elimination. -/
theorem exists_fw_lower_ctx (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (qTab nScr K₀ w₀ : ℕ) (L : MixedSubLower F qTab nScr K₀ 1 w₀)
      (mScr C_bd wMin : ℕ) (hmB : L.B.buildScr ≤ mScr) (hmS : nScr ≤ mScr),
      (¬P.code.ReadsWidth →
        ¬(wrapSubroutineFullWord L.B mScr hmB hmS L.emitOp P).code.ReadsWidth) ∧
      (∀ w, L.B.tableWords 0 w ≤ L.B.extraWords 0 w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((L.B.extraWords 0 w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((L.B.buildTime 0 w + bankSpanTime qTab + mScr + 4 : ℕ) : ℝ) ≤
          (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {w : ℕ}, wMin ≤ w →
        w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, _, hmS, _, htab, hbd_log, hbounds⟩ :=
    exists_fw_lower F hfull Cw hδ 4
  exact ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, hmS,
    fun hc => compileMixedSubCode_not_readsWidth hmS L.hnw hc, htab, hbd_log, hbounds⟩

/-- Prefix initialization certificate for `wrapSubroutineFullWord`. -/
theorem fw_initPrefix_core {F : MixedOpFamily} {r_ds k_init qTab nScr mScr : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    (emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r')
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan) (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg)
    {w base space0 spanTime : ℕ} {params : Fin k_init → ℕ}
    {x₁ : Data (r_ds + subAuxCount qTab mScr)}
    (hw0 : B.w₀ ≤ w) (hprog : ∀ t, (B.prog t).length ≤ 2 ^ w)
    (hfit_sp : Fits w (base + (B.tableWords 0 w + max space0 (B.scrWords 0 w))))
    (hx₁ : x₁.Bounded w)
    (hb : x₁.regs (wrapSubroutineFullWord B mScr hmB hmS emitOp P).baseReg = base)
    (hfr : x₁.regs (wrapSubroutineFullWord B mScr hmB hmS emitOp P).frontierReg =
      base + (B.tableWords 0 w + max space0 (B.scrWords 0 w)))
    (hpar : ∀ j, x₁.regs
      ((wrapSubroutineFullWord B mScr hmB hmS emitOp P).initParams j) = params j)
    (hz : ∀ a ∈ (Block.mk base (B.tableWords 0 w + max space0 (B.scrWords 0 w))).footprint,
      x₁.mem a = 0)
    (hspan : ∀ {x : Data r_ds},
      x.Bounded w → x.regs P.frontierReg = base + B.tableWords 0 w →
      (∀ j, x.regs (P.initParams j) = params j) →
      ∃ y, ExecWithin w (capMixedCode 0 w P.allocSpan) x y spanTime ∧ y.mem = x.mem ∧
        y.regs P.baseReg = base + B.tableWords 0 w ∧
        y.regs P.frontierReg = base + B.tableWords 0 w + space0 ∧
        ∀ j, y.regs (P.initParams j) = params j) :
    let space' := B.tableWords 0 w + max space0 (B.scrWords 0 w)
    ∃ x0 y₄, ExecWithin w (initFullWordParamsCode r_ds qTab mScr) x₁ x0 3 ∧
      x0.mem = x₁.mem ∧
      ExecWithin w (wrapInitPrefixBody B mScr hmB P.allocSpan P.frontierReg) x0
        (embedData (subAuxRegs B mScr base space' w 0 w) y₄)
        (B.buildTime 0 w + bankSpanTime qTab + spanTime + mScr + 1) ∧
      (B.bank base w 0 w).Rep y₄.mem ∧ y₄.Bounded w ∧
      y₄.regs P.baseReg = base + B.tableWords 0 w ∧
      y₄.regs P.frontierReg = base + B.tableWords 0 w + space0 ∧
      (∀ j, y₄.regs (P.initParams j) = params j) ∧
      (∀ a ∈ (Block.mk (base + B.tableWords 0 w) space0).footprint, y₄.mem a = 0) ∧
      Modifies (Block.mk base space').footprint x0.mem y₄.mem := by
  intro space'
  obtain ⟨x0, hx0, hm0, h0l, h0f, h0w, h0p⟩ := initFullWordParamsCode_execWithin
    (r_ds := r_ds) (qTab := qTab) (mScr := mScr) (w := w) x₁
  obtain ⟨hb1, hb2, hb3⟩ := subAux_ne_init3 (subBaseReg r_ds qTab mScr) (Or.inl rfl)
  obtain ⟨hf1, hf2, hf3⟩ := subAux_ne_init3 (subFrontierReg r_ds qTab mScr) (Or.inr rfl)
  have h0b : x0.regs (subBaseReg r_ds qTab mScr) = base := (h0p _ hb1 hb2 hb3).trans hb
  have h0fr : x0.regs (subFrontierReg r_ds qTab mScr) = base + space' :=
    (h0p _ hf1 hf2 hf3).trans hfr
  have h0par (j) : x0.regs (Fin.castAdd _ (P.initParams j)) = params j :=
    let ⟨h1, h2, h3⟩ := castAdd_ne_init3 (qTab := qTab) (mScr := mScr) (P.initParams j)
    (h0p _ h1 h2 h3).trans (hpar j)
  obtain ⟨y₄, hy₄, hrep, hbd, hyb, hyf, hyp, hzy, hmod⟩ := sub_initPrefix_step B hmB P halloc
    hpar_fr hw0 hprog hfit_sp (hx0.bounded hx₁) h0b h0fr h0l h0f h0w h0par
    (by simpa only [hm0] using hz) hspan
  exact ⟨x0, y₄, hx0, hm0, hy₄, hrep, hbd, hyb, hyf, hyp, hzy, hmod⟩

/-! ## §3. Fixed-Capacity Table-Elimination Theorems -/

/-- Derive fixed-capacity word-width and bank validity obligations from `Fits` headroom. -/
theorem mixed_setup_ok {F : MixedOpFamily} {qTab nScr K₀ aMax w₀ : ℕ}
    {L : MixedSubLower F qTab nScr K₀ aMax w₀} {wMin w base space0 Lc Lf : ℕ}
    (hbounds : ∀ {w Lf : ℕ}, max (aMax * Lf) wMin ≤ w →
      max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ Fits w Lf)
    (haw' : max (aMax * Lf) wMin ≤ w)
    (hfit : Fits w (base + space0 + L.B.extraWords Lc Lf)) :
    max (aMax * Lf) w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧
      Fits w Lf ∧ (∀ t, L.B.cMax * (L.B.cap Lc Lf t + 1) ≤ w) ∧
      Fits w (base + (L.B.tableWords Lc Lf + max space0 (L.B.scrWords Lc Lf))) ∧
      (L.B.bank base w Lc Lf).Ok w := by
  obtain ⟨haw, hw0, hprog, hflf⟩ := hbounds haw'
  have hcap_all : ∀ t, L.B.cMax * (L.B.cap Lc Lf t + 1) ≤ w := fun t =>
    (L.B.cMax_mul_cap_add_one_lt_of_fits_scr
      (hfit.of_le ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))) t).le
  have hfit_sp := fit_table_space L.B hfit
  exact ⟨haw, hw0, hprog, hflf, hcap_all, hfit_sp, L.B.bank_ok base w Lc Lf (by fits) hcap_all⟩

/-- Derive full-word `L = w` word-width and bank validity obligations from `Fits` headroom. -/
theorem fw_setup_ok {F : MixedOpFamily} {qTab nScr K₀ w₀ : ℕ}
    {L : MixedSubLower F qTab nScr K₀ 1 w₀} {wMin w base space0 : ℕ}
    (hbounds : ∀ {w : ℕ}, wMin ≤ w →
      w₀ ≤ w ∧ L.B.w₀ ≤ w ∧ ∀ t, (L.B.prog t).length ≤ 2 ^ w)
    (hwm : wMin ≤ w)
    (hfit : Fits w (base + space0 + L.B.extraWords 0 w)) :
    w₀ ≤ w ∧ L.B.w₀ ≤ w ∧
      (∀ t, (L.B.prog t).length ≤ 2 ^ w) ∧ (∀ t, L.B.cMax * (L.B.cap 0 w t + 1) ≤ w) ∧
      Fits w (base + (L.B.tableWords 0 w + max space0 (L.B.scrWords 0 w))) ∧
      (L.B.bank base w 0 w).Ok w := by
  obtain ⟨hw0', hw0, hprog⟩ := hbounds hwm
  have hcap_all : ∀ t, L.B.cMax * (L.B.cap 0 w t + 1) ≤ w := fun t =>
    (L.B.cMax_mul_cap_add_one_lt_of_fits_scr
      (hfit.of_le ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))) t).le
  have hfit_sp := fit_table_space L.B hfit
  exact ⟨hw0', hw0, hprog, hcap_all, hfit_sp, L.B.bank_ok base w 0 w (by fits) hcap_all⟩

/-- Combine `ENNReal` setup-time bounds from an integer component inequality. -/
theorem rand_setup_time_le {a b c d K : ℕ} {s : ℝ≥0∞} (h : a ≤ b + c + d) :
    (a : ℝ≥0∞) + (K : ℝ≥0∞) * s ≤ (K : ℝ≥0∞) * s + b + c + d := by
  rw [add_comm (a : ℝ≥0∞) _]
  simpa only [add_assoc, Nat.cast_add] using add_le_add_right (Nat.cast_le (α := ℝ≥0∞).mpr h) _

/-- Disjointness from `frontierReg` and injectivity preservation for `wrapSubroutine`. -/
theorem wrap_initParams_props {F : MixedOpFamily} {r_ds k_init qTab nScr mScr : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    {emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r'}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init) :
    (∀ j, (wrapSubroutine B mScr hmB hmS emitOp P).initParams j ≠
      (wrapSubroutine B mScr hmB hmS emitOp P).frontierReg) ∧
    (Function.Injective P.initParams →
      Function.Injective (wrapSubroutine B mScr hmB hmS emitOp P).initParams) := by
  obtain ⟨hf1, hf2, hf3⟩ := subAux_ne_init3 (subFrontierReg r_ds qTab mScr) (Or.inr rfl)
  dsimp only [wrapSubroutine]
  refine ⟨Fin.addCases (fun i => by
        rw [Fin.addCases_left]
        exact castAdd_ne_aux (P.initParams i) _ (Nat.le_add_right r_ds 4))
      (fun b => by
        rw [Fin.addCases_right]
        fin_cases b
        · exact hf1.symm
        · exact hf2.symm
        · exact hf3.symm),
    fun hinj a b hab => ?_⟩
  induction a using Fin.addCases with
  | left ia =>
    induction b using Fin.addCases with
    | left ib =>
      simp only [Fin.addCases_left] at hab
      exact congrArg (Fin.castAdd 3) (hinj (Fin.castAdd_injective _ _ hab))
    | right jb =>
      simp only [Fin.addCases_left, Fin.addCases_right] at hab
      obtain ⟨h1, h2, h3⟩ := castAdd_ne_init3 (qTab := qTab) (mScr := mScr) (P.initParams ia)
      fin_cases jb
      · exact absurd hab h1
      · exact absurd hab h2
      · exact absurd hab h3
  | right ja =>
    induction b using Fin.addCases with
    | left ib =>
      simp only [Fin.addCases_left, Fin.addCases_right] at hab
      obtain ⟨h1, h2, h3⟩ := castAdd_ne_init3 (qTab := qTab) (mScr := mScr) (P.initParams ib)
      fin_cases ja
      · exact absurd hab.symm h1
      · exact absurd hab.symm h2
      · exact absurd hab.symm h3
    | right jb =>
      simp only [Fin.addCases_right] at hab
      exact congrArg (Fin.natAdd k_init) (match ja, jb with
        | 0, 0 | 1, 1 | 2, 2 => rfl
        | 0, 1 => absurd (congrArg Fin.val hab) (show r_ds ≠ r_ds + 1 by omega)
        | 0, 2 => absurd (congrArg Fin.val hab) (show r_ds ≠ r_ds + 3 by omega)
        | 1, 0 => absurd (congrArg Fin.val hab) (show r_ds + 1 ≠ r_ds by omega)
        | 1, 2 => absurd (congrArg Fin.val hab) (show r_ds + 1 ≠ r_ds + 3 by omega)
        | 2, 0 => absurd (congrArg Fin.val hab) (show r_ds + 3 ≠ r_ds by omega)
        | 2, 1 => absurd (congrArg Fin.val hab) (show r_ds + 3 ≠ r_ds + 1 by omega))

/-- Disjointness from `frontierReg` and injectivity preservation for `wrapSubroutineFullWord`.
-/
theorem wrap_fw_initParams_props {F : MixedOpFamily} {r_ds k_init qTab nScr mScr : ℕ}
    (B : BankSpec qTab) (hmB : B.buildScr ≤ mScr) (hmS : nScr ≤ mScr)
    {emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r'}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init) :
    (∀ j, (wrapSubroutineFullWord B mScr hmB hmS emitOp P).initParams j ≠
      (wrapSubroutineFullWord B mScr hmB hmS emitOp P).frontierReg) ∧
    (Function.Injective P.initParams →
      Function.Injective (wrapSubroutineFullWord B mScr hmB hmS emitOp P).initParams) :=
  ⟨fun j =>
      castAdd_ne_aux (P.initParams j) (subFrontierReg r_ds qTab mScr) (Nat.le_add_right r_ds 4),
    fun hinj => (Fin.castAdd_injective _ _).comp hinj⟩

/-- Extract `Fits w Lc` from a bounded wrapped data state holding parameter registers. -/
theorem fits_lc_of_wrapPar {F : MixedOpFamily} {r_ds k_init qTab nScr mScr w Lc Lf : ℕ}
    {B : BankSpec qTab} {hmB : B.buildScr ≤ mScr} {hmS : nScr ≤ mScr}
    {emitOp : ∀ {r' : ℕ}, (Fin (4 * qTab + 1) → Fin r') → Fin (F.qCompat + F.qFriendly) →
      Fin r' → Fin r' → Fin r' → (Fin nScr → Fin r') → Code .standard r'}
    {P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init}
    {params : Fin k_init → ℕ} {x₁ : Data (r_ds + subAuxCount qTab mScr)} (hx₁ : x₁.Bounded w)
    (hpar : ∀ j, x₁.regs ((wrapSubroutine B mScr hmB hmS emitOp P).initParams j) =
      Fin.append params ![Lc, Lf, w] j) : Fits w Lc := by
  have h : x₁.regs (subLcReg r_ds qTab mScr) = Lc := wrapPar_aux_eq hpar 0
  exact h ▸ hx₁.1 _

/-- Eliminate `MixedOpFamily` operations from a deterministic `StateTransitionImpl` whose
`allocSpan` uses only standard ops (`Code.AllOps Op.IsStandard`), whose `initParams` avoid
`frontierReg`, and whose init/step memory writes satisfy `DetInitWritesOutside` and
`DetStepWritesOutside` outside the table region `[base, base + tabW Lc Lf)`, adding
parameters `(Lc, Lf, w)` (`k_init + 3`). -/
theorem elimMixed_stateTransition (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan)
    (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C_bd K_span : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.frontierReg) ∧
      (Function.Injective P.initParams → Function.Injective P'.initParams) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      P'.output = Fin.castAdd rAux P.output ∧
      (¬P.allocSpan.ReadsWidth → ¬P'.allocSpan.ReadsWidth) ∧
      (¬P.allocSpan.ReadsWidth → ¬P.initSetup.ReadsWidth → ¬P'.initSetup.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ Lc Lf, tabW Lc Lf ≤ extra Lc Lf ∧
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base Lc Lf : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : WordRAM.StateTransitionImpl (capSubroutine Lc Lf P) D w
          (base + tabW Lc Lf) params s₀),
        max (aMax * Lf) wMin ≤ w →
        Fits w (base + C.space + extra Lc Lf) →
        DetInitWritesOutside base (base + tabW Lc Lf) C →
        DetStepWritesOutside base (base + tabW Lc Lf) C →
        ∃ C' : WordRAM.StateTransitionImpl P' D w base (Fin.append params ![Lc, Lf, w]) s₀,
          C'.space ≤ C.space + extra Lc Lf ∧ C'.spanTime ≤ C.spanTime + K_span ∧
          C'.setupTime ≤ K * C.setupTime + C.spanTime + build Lc Lf + K_span ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          ∀ z, C'.potential z = K * C.potential (z.comap (Fin.castAdd rAux)) := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C_bd, wMin, hmB, hmS,
    hnw1, hnw2, hnw3, hbd, hbounds⟩ := exists_mixed_lower_ctx F P hε
  obtain ⟨hpf, hpi⟩ := wrap_initParams_props L.B hmB hmS (emitOp := L.emitOp) P
  refine ⟨subAuxCount qTab mScr, aMax, cMax, wMin, max 1 (K₀ + nScr), C_bd,
    bankSpanTime qTab + 9, L.B.tableWords, L.B.extraWords,
    fun Lc Lf => L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 4,
    wrapSubroutine L.B mScr hmB hmS L.emitOp P, hpf, hpi, rfl, rfl, hnw1, hnw2, hnw3, hbd,
    fun C haw' hfit hinit hstep_w => ?_⟩
  obtain ⟨haw, hw0, hprog, hflf, hcap_all, hfit_sp, hok⟩ := mixed_setup_ok hbounds haw' hfit
  obtain ⟨C', hsp, _, hsu, hip, hch, harg, hdec, hpot⟩ := elimMixed_det_core L mScr hmS P
    (wrapSubroutine L.B mScr hmB hmS L.emitOp P) rfl rfl rfl rfl rfl rfl rfl rfl
    C haw hcap_all hflf hfit (sub_params_not_clear_wrap C.params_not_clear)
    (sub_span_exec_wrap L.B (hm7_of_buildScr hmB) P halloc hpar_fr hw0 hfit_sp C.span_exec)
    (fun {x₁} hx₁ hb hfr hpar hz => sub_det_setup L mScr hmS rfl haw hok
      (fits_lc_of_wrapPar hx₁ hpar) hflf hfit_sp
      (mixed_wrap_initPrefix L hmB hmS P halloc hpar_fr hw0 hprog hfit_sp
        hx₁ hb hfr hpar hz C.span_exec) hinit) hstep_w
  exact ⟨C', hsp, by omega, by
    dsimp only at hsu ⊢
    omega, hip, hch, harg, hdec, hpot⟩

/-- Space-efficient `Lc = 0`, `Lf = L` deterministic specialization under `L ≤ logWidth Cw M`,
assuming standard `allocSpan`, `initParams` disjoint from `frontierReg`, and table-avoiding writes
(`DetInitWritesOutside`, `DetStepWritesOutside`), hoisting `(extra L, build L)` bounds outside
`Fits`. -/
theorem elimFriendly_space_stateTransition (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan)
    (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C_bd K_span : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.frontierReg) ∧
      (Function.Injective P.initParams → Function.Injective P'.initParams) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      P'.output = Fin.castAdd rAux P.output ∧
      (¬P.allocSpan.ReadsWidth → ¬P'.allocSpan.ReadsWidth) ∧
      (¬P.allocSpan.ReadsWidth → ¬P.initSetup.ReadsWidth → ¬P'.initSetup.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ L, tabW L ≤ extra L) ∧
      (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base L : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : WordRAM.StateTransitionImpl (capSubroutine 0 L P) D w
          (base + tabW L) params s₀),
        max (aMax * L) wMin ≤ w → Fits w (base + C.space + extra L) →
        DetInitWritesOutside base (base + tabW L) C →
        DetStepWritesOutside base (base + tabW L) C →
        ∃ C' : WordRAM.StateTransitionImpl P' D w base (Fin.append params ![0, L, w]) s₀,
          C'.space ≤ C.space + extra L ∧ C'.spanTime ≤ C.spanTime + K_span ∧
          C'.setupTime ≤ K * C.setupTime + C.spanTime + build L + K_span ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          ∀ z, C'.potential z = K * C.potential (z.comap (Fin.castAdd rAux)) := by
  obtain ⟨rAux, aMax, cMax, wMin, K, C₀, K_span, tabW, extra, build, P', hpf, hpi, hpin, hpout,
    hnw1, hnw2, hnw3, hbd, helim⟩ := elimMixed_stateTransition F P halloc hpar_fr
      (ε := min δ 1 / (max Cw 1 : ℕ)) (div_pos (lt_min hδ zero_lt_one) (by positivity))
  exact ⟨rAux, aMax, wMin, K, 3 * C₀, K_span, tabW 0, extra 0, build 0,
    P', hpf, hpi, hpin, hpout, hnw1, hnw2, hnw3, fun L => (hbd 0 L).1,
    fun {L M} hL_log => let ⟨_, he, hb⟩ := hbd 0 L
      ⟨bound_of_logWidth hδ hL_log (by simpa only [Nat.mul_zero, pow_zero] using he),
        bound_of_logWidth hδ hL_log (by simpa only [Nat.mul_zero, pow_zero] using hb)⟩,
    fun C haw hfit hinit hstep => helim C haw hfit hinit hstep⟩

/-- Full-word `L = w` deterministic specialization under `FullWordFriendly`, keeping unchanged
parameters `params : Fin k_init → ℕ` via `Op.width`, assuming standard `allocSpan`, `initParams`
disjoint from `frontierReg`, and table-avoiding writes (`DetInitWritesOutside`,
`DetStepWritesOutside`). At a fixed width, `wMin ≤ w` and the per-implementation
address-headroom guard `Fits w (base + C.space + extra w)` (i.e.
`base + C.space + extra w < 2 ^ w`) are the two numerical guards of the execution clause. The
`w ≤ logWidth Cw M` premise is used separately in the preceding conjunct to bound `extra w` and
`build w` by `O((max M 1) ^ δ)` in terms of `M`. -/
theorem elimFriendly_fullWord_stateTransition (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan)
    (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd K_span : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + rAux) k_init),
      (∀ j, P'.initParams j ≠ P'.frontierReg) ∧
      (Function.Injective P.initParams → Function.Injective P'.initParams) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      P'.output = Fin.castAdd rAux P.output ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ w, tabW w ≤ extra w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : WordRAM.StateTransitionImpl (capSubroutine 0 w P) D w
          (base + tabW w) params s₀),
        wMin ≤ w → Fits w (base + C.space + extra w) →
        DetInitWritesOutside base (base + tabW w) C →
        DetStepWritesOutside base (base + tabW w) C →
        ∃ C' : WordRAM.StateTransitionImpl P' D w base params s₀,
          C'.space ≤ C.space + extra w ∧ C'.spanTime ≤ C.spanTime + K_span ∧
          C'.setupTime ≤ K * C.setupTime + C.spanTime + build w + K_span ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          ∀ z, C'.potential z = K * C.potential (z.comap (Fin.castAdd rAux)) := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, hmS, hnw, htab, hbd_log, hbounds⟩ :=
    exists_fw_lower_ctx F hfull P Cw hδ
  let P' := wrapSubroutineFullWord L.B mScr hmB hmS L.emitOp P
  obtain ⟨hpf, hpi⟩ := wrap_fw_initParams_props L.B hmB hmS (emitOp := L.emitOp) P
  refine ⟨subAuxCount qTab mScr, wMin, max 1 (K₀ + nScr), C_bd, bankSpanTime qTab + 9,
    L.B.tableWords 0, L.B.extraWords 0,
    fun w => L.B.buildTime 0 w + bankSpanTime qTab + mScr + 4, P',
    hpf, hpi, rfl, rfl, hnw, htab, hbd_log, ?_⟩
  intro D w base params s₀ C hwm hfit hinit hstep_w
  obtain ⟨hw0', hw0, hprog, hcap_all, hfit_sp, hok⟩ := fw_setup_ok hbounds hwm hfit
  obtain ⟨C', hsp, _, hsu, hip, hch, harg, hdec, hpot⟩ := elimMixed_det_core L mScr hmS P P'
    rfl rfl rfl rfl rfl rfl rfl rfl C (max_le (one_mul w).le hw0') hcap_all
    Nat.lt_two_pow_self hfit (sub_params_not_clear_fw C.params_not_clear)
    (sub_span_exec_fw L.B (hm7_of_buildScr hmB) P halloc hpar_fr hw0 hfit_sp C.span_exec)
    (fun {x₁} hx₁ hb hfr hpar hz => by
      obtain ⟨x0, y₄, hx0, hm0, hy₄, hrep, hbd', hyb, hyf, hyp, hzy, hmod⟩ := fw_initPrefix_core L.B
        hmB hmS L.emitOp P halloc hpar_fr hw0 hprog hfit_sp hx₁ hb hfr hpar hz C.span_exec
      obtain ⟨y, hy, hfr', hrep', hy_bd, haux', hcrep', hpot', hmod'⟩ := sub_det_setup L mScr hmS
        rfl (max_le (one_mul w).le hw0') hok (fits_zero w) Nat.lt_two_pow_self hfit_sp
        ⟨y₄, hy₄, hrep, hbd', hyb, hyf, hyp, hzy, hmod⟩ hinit
      exact ⟨y, hx0.seq hy, hfr', hrep', hy_bd, haux', hcrep', hpot',
        fun a ha => (hmod' a ha).trans (congrFun hm0 a)⟩) hstep_w
  exact ⟨C', hsp, by omega, by
    dsimp only at hsu ⊢
    omega, hip, hch, harg, hdec, hpot⟩

/-- Randomized fixed-capacity `MixedOpFamily` table elimination preserving `Seed`, `seedLaw`,
`seedSlack`, and `singleState`, assuming standard `allocSpan`, `initParams` disjoint from
`frontierReg`, and table-avoiding writes (`RandInitWritesOutside`, `RandStepWritesOutside`),
adding parameters `(Lc, Lf, w)` (`k_init + 3`). -/
theorem elimMixed_randStateTransition (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan)
    (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg) {ε : ℝ} (hε : 0 < ε) :
    ∃ (rAux aMax cMax wMin K C_bd K_span : ℕ) (tabW extra build : ℕ → ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.frontierReg) ∧
      (Function.Injective P.initParams → Function.Injective P'.initParams) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      P'.output = Fin.castAdd rAux P.output ∧
      (¬P.allocSpan.ReadsWidth → ¬P'.allocSpan.ReadsWidth) ∧
      (¬P.allocSpan.ReadsWidth → ¬P.initSetup.ReadsWidth → ¬P'.initSetup.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ Lc Lf, tabW Lc Lf ≤ extra Lc Lf ∧
        ((extra Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf)) ∧
        ((build Lc Lf : ℕ) : ℝ) ≤ (C_bd : ℝ) * ((2 : ℝ) ^ ((cMax + 1) * Lc) + (2 : ℝ) ^ (ε * Lf))) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base Lc Lf : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Randomized.StateTransitionImpl (capSubroutine Lc Lf P) D w
          (base + tabW Lc Lf) params s₀),
        max (aMax * Lf) wMin ≤ w →
        Fits w (base + C.space + extra Lc Lf) →
        RandInitWritesOutside base (base + tabW Lc Lf) C →
        RandStepWritesOutside base (base + tabW Lc Lf) C →
        ∃ C' : Randomized.StateTransitionImpl P' D w base (Fin.append params ![Lc, Lf, w]) s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
          C'.singleState = C.singleState ∧ C'.space ≤ C.space + extra Lc Lf ∧
          C'.spanTime ≤ C.spanTime + K_span ∧
          C'.setupTime ≤ (K : ℝ≥0∞) * C.setupTime + C.spanTime + build Lc Lf + K_span ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          HEq C'.potential (fun θ (z : Data (r_ds + rAux)) =>
            K * C.potential θ (z.comap (Fin.castAdd rAux))) := by
  obtain ⟨qTab, nScr, K₀, aMax, cMax, w₀, L, mScr, C_bd, wMin, hmB, hmS,
    hnw1, hnw2, hnw3, hbd, hbounds⟩ := exists_mixed_lower_ctx F P hε
  let P' := wrapSubroutine L.B mScr hmB hmS L.emitOp P
  obtain ⟨hpf, hpi⟩ := wrap_initParams_props L.B hmB hmS (emitOp := L.emitOp) P
  refine ⟨subAuxCount qTab mScr, aMax, cMax, wMin, max 1 (K₀ + nScr), C_bd,
    bankSpanTime qTab + 9, L.B.tableWords, L.B.extraWords,
    fun Lc Lf => L.B.buildTime Lc Lf + bankSpanTime qTab + mScr + 4, P',
    hpf, hpi, rfl, rfl, hnw1, hnw2, hnw3, hbd, ?_⟩
  intro D w base Lc Lf params s₀ C haw' hfit hinit hstep_w
  obtain ⟨haw, hw0, hprog, hflf, hcap_all, hfit_sp, hok⟩ := mixed_setup_ok hbounds haw' hfit
  obtain ⟨C', hs1, hs2, hs3, hs4, hsp, _, hsu, hip, hch, harg, hdec, hpot⟩ :=
    elimMixed_rand_core L mScr hmS P P'
      rfl rfl rfl rfl rfl rfl rfl rfl C haw hcap_all hflf hfit
      (sub_params_not_clear_wrap C.params_not_clear)
      (sub_span_exec_wrap L.B (hm7_of_buildScr hmB) P halloc hpar_fr hw0 hfit_sp C.span_exec)
      (fun {x₁} hx₁ hb hfr hpar hz => sub_rand_setup L mScr hmS rfl haw hok
        (fits_lc_of_wrapPar hx₁ hpar) hflf hfit_sp
        (mixed_wrap_initPrefix L hmB hmS P halloc hpar_fr hw0 hprog hfit_sp
          hx₁ hb hfr hpar hz C.span_exec) hinit) hstep_w
  exact ⟨C', hs1, hs2, hs3, hs4, hsp, by omega, hsu ▸ rand_setup_time_le (by
    dsimp only
    omega), hip, hch, harg, hdec, hpot⟩

/-- Space-efficient `Lc = 0`, `Lf = L` randomized specialization under `L ≤ logWidth Cw M`,
assuming standard `allocSpan`, `initParams` disjoint from `frontierReg`, and table-avoiding writes
(`RandInitWritesOutside`, `RandStepWritesOutside`), hoisting `(extra L, build L)` bounds outside
`Fits`. -/
theorem elimFriendly_space_randStateTransition (F : MixedOpFamily) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan)
    (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux aMax wMin K C_bd K_span : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + rAux) (k_init + 3)),
      (∀ j, P'.initParams j ≠ P'.frontierReg) ∧
      (Function.Injective P.initParams → Function.Injective P'.initParams) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      P'.output = Fin.castAdd rAux P.output ∧
      (¬P.allocSpan.ReadsWidth → ¬P'.allocSpan.ReadsWidth) ∧
      (¬P.allocSpan.ReadsWidth → ¬P.initSetup.ReadsWidth → ¬P'.initSetup.ReadsWidth) ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ L, tabW L ≤ extra L) ∧
      (∀ {L M : ℕ}, L ≤ logWidth Cw M →
        ((extra L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build L : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base L : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Randomized.StateTransitionImpl (capSubroutine 0 L P) D w
          (base + tabW L) params s₀),
        max (aMax * L) wMin ≤ w → Fits w (base + C.space + extra L) →
        RandInitWritesOutside base (base + tabW L) C →
        RandStepWritesOutside base (base + tabW L) C →
        ∃ C' : Randomized.StateTransitionImpl P' D w base (Fin.append params ![0, L, w]) s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
          C'.singleState = C.singleState ∧ C'.space ≤ C.space + extra L ∧
          C'.spanTime ≤ C.spanTime + K_span ∧
          C'.setupTime ≤ (K : ℝ≥0∞) * C.setupTime + C.spanTime + build L + K_span ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          HEq C'.potential (fun θ (z : Data (r_ds + rAux)) =>
            K * C.potential θ (z.comap (Fin.castAdd rAux))) := by
  let ε : ℝ := min δ 1 / (max Cw 1 : ℕ)
  obtain ⟨rAux, aMax, cMax, wMin, K, C₀, K_span, tabW, extra, build, P', hpf, hpi, hpin, hpout,
    hnw1, hnw2, hnw3, hbd, helim⟩ := elimMixed_randStateTransition F P halloc hpar_fr
      (div_pos (lt_min hδ zero_lt_one) (by positivity) : 0 < ε)
  exact ⟨rAux, aMax, wMin, K, 3 * C₀, K_span, tabW 0, extra 0, build 0,
    P', hpf, hpi, hpin, hpout, hnw1, hnw2, hnw3, fun L => (hbd 0 L).1,
    fun {L M} hL_log => let ⟨_, he, hb⟩ := hbd 0 L
      ⟨bound_of_logWidth hδ hL_log (by simpa only [Nat.mul_zero, pow_zero] using he),
        bound_of_logWidth hδ hL_log (by simpa only [Nat.mul_zero, pow_zero] using hb)⟩,
    fun C haw hfit hinit hstep => helim C haw hfit hinit hstep⟩

/-- Full-word `L = w` randomized specialization under `FullWordFriendly`, keeping unchanged
parameters `params : Fin k_init → ℕ` via `Op.width`, assuming standard `allocSpan`, `initParams`
disjoint from `frontierReg`, and table-avoiding writes (`RandInitWritesOutside`,
`RandStepWritesOutside`). At a fixed width, `wMin ≤ w` and the per-implementation
address-headroom guard `Fits w (base + C.space + extra w)` (i.e.
`base + C.space + extra w < 2 ^ w`) are the two numerical guards of the execution clause. The
`w ≤ logWidth Cw M` premise is used separately in the preceding conjunct to bound `extra w` and
`build w` by `O((max M 1) ^ δ)` in terms of `M`. -/
theorem elimFriendly_fullWord_randStateTransition (F : MixedOpFamily)
    (hfull : ∀ j, FullWordFriendly (F.friendly j)) {r_ds k_init : ℕ}
    (P : Cslib.WordRAM.SubroutineCode (F.toBasis .standard none none) r_ds k_init)
    (halloc : Code.AllOps Op.IsStandard P.allocSpan)
    (hpar_fr : ∀ j, P.initParams j ≠ P.frontierReg) (Cw : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (rAux wMin K C_bd K_span : ℕ) (tabW extra build : ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (r_ds + rAux) k_init),
      (∀ j, P'.initParams j ≠ P'.frontierReg) ∧
      (Function.Injective P.initParams → Function.Injective P'.initParams) ∧
      P'.input = Fin.addCases P.input (fun _ => false) ∧
      P'.output = Fin.castAdd rAux P.output ∧
      (¬P.code.ReadsWidth → ¬P'.code.ReadsWidth) ∧
      (∀ w, tabW w ≤ extra w) ∧
      (∀ {w M : ℕ}, w ≤ logWidth Cw M →
        ((extra w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ ∧
        ((build w : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ δ) ∧
      ∀ {D : StateTransitionSpec.{u, v, z}} {w base : ℕ} {params : Fin k_init → ℕ}
        {s₀ : D.State} (C : Randomized.StateTransitionImpl (capSubroutine 0 w P) D w
          (base + tabW w) params s₀),
        wMin ≤ w → Fits w (base + C.space + extra w) →
        RandInitWritesOutside base (base + tabW w) C →
        RandStepWritesOutside base (base + tabW w) C →
        ∃ C' : Randomized.StateTransitionImpl P' D w base params s₀,
          C'.Seed = C.Seed ∧ HEq C'.seedLaw C.seedLaw ∧ C'.seedSlack = C.seedSlack ∧
          C'.singleState = C.singleState ∧ C'.space ≤ C.space + extra w ∧
          C'.spanTime ≤ C.spanTime + K_span ∧
          C'.setupTime ≤ (K : ℝ≥0∞) * C.setupTime + C.spanTime + build w + K_span ∧
          C'.initPotential = K * C.initPotential ∧
          (∀ s o, C'.charge s o = K * C.charge s o) ∧
          C'.argMatch = (fun o regs => C.argMatch o (regs ∘ Fin.castAdd rAux)) ∧
          C'.decode = (fun o regs => C.decode o (regs ∘ Fin.castAdd rAux)) ∧
          HEq C'.potential (fun θ (z : Data (r_ds + rAux)) =>
            K * C.potential θ (z.comap (Fin.castAdd rAux))) := by
  obtain ⟨qTab, nScr, K₀, w₀, L, mScr, C_bd, wMin, hmB, hmS, hnw, htab, hbd_log, hbounds⟩ :=
    exists_fw_lower_ctx F hfull P Cw hδ
  let P' := wrapSubroutineFullWord L.B mScr hmB hmS L.emitOp P
  obtain ⟨hpf, hpi⟩ := wrap_fw_initParams_props L.B hmB hmS (emitOp := L.emitOp) P
  refine ⟨subAuxCount qTab mScr, wMin, max 1 (K₀ + nScr), C_bd, bankSpanTime qTab + 9,
    L.B.tableWords 0, L.B.extraWords 0,
    fun w => L.B.buildTime 0 w + bankSpanTime qTab + mScr + 4, P',
    hpf, hpi, rfl, rfl, hnw, htab, hbd_log, ?_⟩
  intro D w base params s₀ C hwm hfit hinit hstep_w
  obtain ⟨hw0', hw0, hprog, hcap_all, hfit_sp, hok⟩ := fw_setup_ok hbounds hwm hfit
  obtain ⟨C', hs1, hs2, hs3, hs4, hsp, _, hsu, hip, hch, harg, hdec, hpot⟩ :=
    elimMixed_rand_core L mScr hmS P P'
      rfl rfl rfl rfl rfl rfl rfl rfl C (max_le (one_mul w).le hw0') hcap_all
      Nat.lt_two_pow_self hfit (sub_params_not_clear_fw C.params_not_clear)
      (sub_span_exec_fw L.B (hm7_of_buildScr hmB) P halloc hpar_fr hw0 hfit_sp C.span_exec)
      (fun {x₁} hx₁ hb hfr hpar hz => by
        obtain ⟨x0, y₄, hx0, hm0, hy₄, hrep, hbd', hyb, hyf, hyp, hzy, hmod⟩ := fw_initPrefix_core
          L.B hmB hmS L.emitOp P halloc hpar_fr hw0 hprog hfit_sp hx₁ hb hfr hpar hz C.span_exec
        obtain ⟨ν₀, hdist, hseed, hp⟩ := sub_rand_setup L mScr hmS rfl (max_le (one_mul w).le hw0')
          hok (fits_zero w) Nat.lt_two_pow_self hfit_sp
          ⟨y₄, hy₄, hrep, hbd', hyb, hyf, hyp, hzy, hmod⟩ hinit
        exact ⟨ν₀, (ExecCodeDist.of_execWithin hx0).seq_pure hdist, hseed, fun p hpm => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hp p hpm
          exact ⟨h1, h2, h3, h4, h5, h6, fun a ha => (h7 a ha).trans (congrFun hm0 a)⟩⟩) hstep_w
  exact ⟨C', hs1, hs2, hs3, hs4, hsp, by omega, by
    rw [hsu, ← add_assoc, ← Nat.cast_add]
    dsimp only
    exact rand_setup_time_le (by omega), hip, hch, harg, hdec, hpot⟩

/-! ## Inline Non-Vacuous Sanity Checks -/

private def stfPopFam : MixedOpFamily :=
  ⟨0, 1, Fin.elim0, ![popcountBitOp], fun i => i.elim0,
    Fin.forall_fin_one.mpr popcountBitOp_nonAdaptiveFriendly.toLookupTableFriendly⟩

private abbrev stfPopSpec : StateTransitionSpec :=
  StateTransitionSpec.ofFn (Result := fun _ : Unit => ℕ)
    (fun (s : ℕ) _ => (s, popcountBitOp 3 ⟨s % 8, Nat.mod_lt s (by decide)⟩)) (fun _ _ => True)

private def stfPopRaw :
    Cslib.WordRAM.SubroutineCode (stfPopFam.toBasis .standard none none) 8 0 where
  allocSpan := .seq (.op (.copy 3 4))
    (.seq (.op (.const 6 1)) (.op (.alu (.inl (.bin .add)) 4 ![4, 6])))
  initSetup := .seq (.op (.const 6 5)) (.op (.store 3 6))
  code := .seq (.op (.load 6 3))
    (.seq (.op (.const 7 3)) (.op (.alu (.inr ⟨0, by decide⟩) 5 ![7, 6])))
  frontierReg := 4
  baseReg := 3
  initParams := Fin.elim0
  curReg := 0
  zeroReg := 1
  oneReg := 2
  incCur := .alu (.inl (.bin .add)) 0 ![0, 2]
  input := fun _ => false
  output := 5

private theorem stfPop_alloc_init {w tabW : ℕ} (hw : 4 ≤ w) (hft : Fits w (tabW + 1)) :
    (∀ {x : Data 8}, x.regs 4 = tabW →
      ∃ y, ExecWithin w (capMixedCode 0 3 stfPopRaw.allocSpan) x y 3 ∧ y.mem = x.mem ∧
        y.regs 3 = tabW ∧ y.regs 4 = tabW + 1 ∧ ∀ j : Fin 0, y.regs (Fin.elim0 j) = Fin.elim0 j) ∧
    (∀ {x₁ : Data 8}, x₁.Bounded w → x₁.regs 3 = tabW → x₁.regs 4 = tabW + 1 →
      ∃ y ts, TraceExec w (capMixedCode 0 3 stfPopRaw.initSetup) x₁ y 2 ts ∧
        (∀ a ∈ Probe.writes ts, a < 0 ∨ tabW ≤ a) ∧
        y.regs 4 = tabW + 1 ∧ y.Bounded w ∧ y.regs 3 = tabW ∧ y.mem tabW = 5 ∧
        Modifies (Block.mk tabW 1).footprint x₁.mem y.mem) := by
  let Bw := stfPopFam.toBasis .standard (some 0) (some 3)
  have hlt16 : ∀ n < 16, Fits w n := fun n hn => hn.trans_le (Nat.pow_le_pow_right two_pos hw)
  refine ⟨fun {x} h4 => ?_, fun {x₁} hx₁ h3 h4 => ?_⟩
  · have e1 : ExecWithin (B := Bw) w (.op (.copy 3 4)) x (x.set 3 tabW) 1 :=
      ⟨1, le_rfl, .op (by simp only [Op.eval, h4])⟩
    have e2 : ExecWithin (B := Bw) w (.op (.const 6 1)) (x.set 3 tabW) ((x.set 3 tabW).set 6 1) 1 :=
      ⟨1, le_rfl, .op (by simp only [Op.eval, Data.put_of_fits (hlt16 1 (by decide))])⟩
    let x2 := (x.set 3 tabW).set 6 1
    have hargs : x2.regs ∘ ![4, 6] = ![tabW, 1] := funext fun i => by
      fin_cases i
      · exact h4
      · rfl
    have e3 : ExecWithin (B := Bw) w (.op (.alu (.inl (.bin .add)) 4 ![4, 6])) x2
        (x2.set 4 (tabW + 1)) 1 :=
      ⟨1, le_rfl, .op (by
        change ((some ((x2.regs ∘ ![4, 6]) 0 + (x2.regs ∘ ![4, 6]) 1)) >>= Data.put w x2 4) = _
        rw [hargs]
        exact Data.put_of_fits hft)⟩
    exact ⟨_, e1.seq (e2.seq e3), rfl, rfl, by
      dsimp only [Data.set]
      exact Function.update_self .., fun j => j.elim0⟩
  · let y : Data 8 := (x₁.set 6 5).write tabW 5
    have t1 : TraceExec (B := Bw) w (.op (.const 6 5)) x₁ (x₁.set 6 5) 1 _ :=
      .op (by simp only [Op.eval, Data.put_of_fits (hlt16 5 (by decide))])
    have t2 : TraceExec (B := Bw) w (.op (.store 3 6)) (x₁.set 6 5) y 1 _ :=
      .op (by simp only [Op.eval, Data.set_regs,
        Function.update_of_ne (show (3 : Fin 8) ≠ 6 by decide), Function.update_self, h3, y])
    have hyb : y.Bounded w := ⟨(hx₁.set (hlt16 5 (by decide))).1, fun a => by
      dsimp only [y, Data.write]
      by_cases ha : a = tabW
      · subst ha
        rw [Function.update_self]
        exact hlt16 5 (by decide)
      · rw [Function.update_of_ne ha]
        exact hx₁.2 a⟩
    exact ⟨y, _, t1.seq t2, fun a ha => Or.inr (by
        simp only [Probe.writes_append, Op.probes, Probe.writes, Data.set_regs,
          Function.update_of_ne (show (3 : Fin 8) ≠ 6 by decide), h3, Finset.mem_union,
          Finset.notMem_empty, Finset.mem_singleton, or_false, false_or] at ha
        exact ha.symm.le),
      h4, hyb, h3, by
        dsimp only [y, Data.write]
        exact Function.update_self ..,
      fun a ha => Function.update_of_ne (fun (he : a = tabW) => ha
        (Block.mem_footprint.mpr ⟨he ▸ le_rfl, by
          dsimp only [Block.Owns]
          omega⟩)) _ _⟩

private theorem stfPop_code_trace {w tabW : ℕ} (hw : 4 ≤ w) {x : Data 8} (hx : x.Bounded w)
    (h3 : x.regs 3 = tabW) (hm : x.mem tabW = 5) :
    ∃ ts, TraceExec w (capMixedCode 0 3 stfPopRaw.code) x (((x.set 6 5).set 7 3).set 5 2) 3 ts ∧
      Probe.writes ts = ∅ ∧ (((x.set 6 5).set 7 3).set 5 2).regs 5 = 2 ∧
      (((x.set 6 5).set 7 3).set 5 2).Bounded w ∧
      (((x.set 6 5).set 7 3).set 5 2).regs 3 = tabW ∧
      (((x.set 6 5).set 7 3).set 5 2).mem = x.mem := by
  let Bw := stfPopFam.toBasis .standard (some 0) (some 3)
  have hlt16 : ∀ n < 16, Fits w n := fun n hn => hn.trans_le (Nat.pow_le_pow_right two_pos hw)
  let x1 := x.set 6 5
  let x2 := x1.set 7 3
  have t1 : TraceExec (B := Bw) w (.op (.load 6 3)) x x1 1 _ :=
    .op (by simp only [Op.eval, h3, hm, x1])
  have t2 : TraceExec (B := Bw) w (.op (.const 7 3)) x1 x2 1 _ :=
    .op (by simp only [Op.eval, Data.put_of_fits (hlt16 3 (by decide)), x2])
  have hargs : x2.regs ∘ ![7, 6] = ![3, 5] := funext fun i => by fin_cases i <;> rfl
  have hval : Bw.interp w (.inr ⟨0, by decide⟩) (x2.regs ∘ ![7, 6]) = some 2 := by
    simp only [Bw, stfPopFam, MixedOpFamily.toBasis, extendBitOps, hargs]
    decide
  have t3 : TraceExec (B := Bw) w (.op (.alu (.inr ⟨0, by decide⟩) 5 ![7, 6])) x2
      (x2.set 5 2) 1 _ :=
    .op (by
      change (Bw.interp w (.inr ⟨0, by decide⟩) (x2.regs ∘ ![7, 6]) >>= Data.put w x2 5) = _
      rw [hval]
      exact Data.put_of_fits (hlt16 2 (by decide)))
  exact ⟨_, t1.seq (t2.seq t3), by
      simp only [Probe.writes_append, Op.probes, Probe.writes, Finset.union_empty],
    by
      dsimp only [Data.set]
      exact Function.update_self ..,
    ((hx.set (hlt16 5 (by decide))).set (hlt16 3 (by decide))).set (hlt16 2 (by decide)), h3, rfl⟩

private theorem stfPopDetImpl {w tabW : ℕ} (hw : 4 ≤ w) (hft : Fits w (tabW + 1)) :
    Nonempty { C : WordRAM.StateTransitionImpl (capSubroutine 0 3 stfPopRaw) stfPopSpec
      w tabW Fin.elim0 5 // C.space = 1 ∧ C.setupTime = 2 ∧ C.initPotential = 0 ∧
        (∀ s x, C.rep s x ↔ s = 5 ∧ x.Bounded w ∧ x.regs 3 = tabW ∧ x.mem tabW = 5) ∧
        (∀ x, C.potential x = 0) ∧ (∀ s o, C.charge s o = 3) ∧
        (∀ o regs, C.decode o regs = some (regs 5)) ∧
        DetInitWritesOutside 0 tabW C ∧ DetStepWritesOutside 0 tabW C } := by
  obtain ⟨hsp, hin⟩ := stfPop_alloc_init hw hft
  have hpc : popcountBitOp 3 ⟨5 % 8, by decide⟩ = 2 := by decide
  refine ⟨⟨{
    space := 1, spanTime := 3, setupTime := 2, initPotential := 0, charge := fun _ _ => 3
    rep := fun s x => s = 5 ∧ x.Bounded w ∧ x.regs 3 = tabW ∧ x.mem tabW = 5
    potential := fun _ => 0, encode := fun _ _ => 0, argMatch := fun _ _ => True
    decode := fun _ regs => some (regs 5), bounded := fun ⟨_, hx, _, _⟩ => hx
    arguments_fit := fun _ _ _ hi => absurd hi Bool.false_ne_true
    encode_matches := fun _ _ => trivial
    rep_supported := fun hr hm hx ⟨hs, _, h3, h5⟩ => ⟨hs, hx, (hr 3 rfl).trans h3,
      (hm tabW (Block.mem_footprint.mpr ⟨le_rfl, Nat.lt_succ_self tabW⟩)).trans h5⟩
    potential_supported := fun _ _ _ => rfl, clear_nodup := by decide
    params_not_clear := fun j => j.elim0
    incCur_eval := fun {x} h1 hf => by
      have hargs : x.regs ∘ ![0, 2] = ![x.regs 0, 1] := funext fun i => by
        fin_cases i
        · rfl
        · exact h1
      change (some ((x.regs ∘ ![0, 2]) 0 + (x.regs ∘ ![0, 2]) 1) >>= Data.put w x 0) = _
      rw [hargs]
      exact Data.put_of_fits hf
    span_exec := fun _ h4 _ => hsp h4
    setup_exec := fun hx₁ h3 h4 _ _ => let ⟨y, _, ht, _, hf, hb, h3', hm, hmod⟩ := hin hx₁ h3 h4
      ⟨y, ⟨2, le_rfl, ht.exec⟩, hf, ⟨rfl, hb, h3', hm⟩, le_rfl, hmod⟩
    step_exec := fun _ ⟨hs, hx, h3, hm⟩ _ _ =>
      let ⟨_, ht, _, h5, hb, h3', hme⟩ := stfPop_code_trace hw hx h3 hm
      ⟨_, 5, 2, 3, ht.exec, Prod.ext hs.symm (hs ▸ hpc.symm), congrArg some h5,
        ⟨rfl, hb, h3', hme ▸ hm⟩, fun _ _ => congrFun hme _, le_rfl⟩ },
    rfl, rfl, rfl, fun _ _ => Iff.rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun hx₁ h3 h4 _ _ => let ⟨y, ts, ht, ho, hf, hb, h3', hm, hmd⟩ := hin hx₁ h3 h4
      ⟨y, 2, ts, le_rfl, ht, ho, hf, ⟨rfl, hb, h3', hm⟩, le_rfl, hmd⟩,
    fun _ ⟨hs, hx, h3, hm⟩ _ _ =>
      let ⟨ts, ht, ho, h5, hb, h3', hme⟩ := stfPop_code_trace hw hx h3 hm
      ⟨_, 5, 2, 3, ts, ht, fun _ ha => by simp only [ho, Finset.notMem_empty] at ha,
        Prod.ext hs.symm (hs ▸ hpc.symm), congrArg some h5, ⟨rfl, hb, h3', hme ▸ hm⟩,
        fun _ _ => congrFun hme _, le_rfl⟩⟩⟩

private theorem stfPop_env {r wMin aMax : ℕ} {tabW extra : ℕ → ℕ}
    (P' : Cslib.WordRAM.SubroutineCode .standard r 3) (sp : ℕ) (htab : tabW 3 ≤ extra 3)
    (hpf : ∀ j, P'.initParams j ≠ P'.frontierReg) (hpi : Function.Injective P'.initParams) :
    let w := max (max 7 wMin) (max (aMax * 3) (extra 3 + 2))
    4 ≤ w ∧ w ≤ logWidth 1 (2 ^ w) ∧ max (aMax * 3) wMin ≤ w ∧
      Fits w (0 + 1 + extra 3) ∧ Fits w (tabW 3 + 1) ∧
      (sp + 5 ∉ (Block.mk 0 sp).footprint) ∧
      ∃ x0 : Data r, x0.Bounded w ∧ x0.regs P'.frontierReg = 0 ∧
        (∀ j, x0.regs (P'.initParams j) = Fin.append Fin.elim0 ![0, 3, w] j) ∧
        (∀ a ∈ (Block.mk 0 sp).footprint, x0.mem a = 0) ∧ x0.mem (sp + 5) = 99 := by
  intro w
  have hw7 : 7 ≤ w := (le_max_left 7 wMin).trans (le_max_left _ _)
  have hfit : Fits w (0 + 1 + extra 3) :=
    (show 0 + 1 + extra 3 < w by omega).trans Nat.lt_two_pow_self
  have hlt : ∀ n < 128, Fits w n := fun n hn => hn.trans_le (Nat.pow_le_pow_right two_pos hw7)
  refine ⟨by omega, by simp only [logWidth, one_mul, Nat.log_pow Nat.one_lt_two, Nat.le_add_right],
    max_le ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right 7 wMin).trans (le_max_left _ _)),
    hfit, by fits, fun h => by
      simp only [Block.mem_footprint, Block.Owns, zero_add] at h
      omega,
    ⟨fun i => if i = P'.initParams 1 then 3 else if i = P'.initParams 2 then w else 0,
      fun a => if a = sp + 5 then 99 else 0⟩,
    ⟨fun _ => by
        dsimp only
        split_ifs <;> first | exact hlt _ (by decide) | exact Nat.lt_two_pow_self,
      fun _ => by
        dsimp only
        split_ifs <;> exact hlt _ (by decide)⟩,
    by simp only [(hpf 1).symm, (hpf 2).symm, ↓reduceIte],
    fun j => by
      fin_cases j
      · dsimp only
        rw [ite_eq_right_iff.mpr fun h => absurd (hpi h) (by decide),
          ite_eq_right_iff.mpr fun h => absurd (hpi h) (by decide)]
        rfl
      · simp only [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, ↓reduceIte]
        rfl
      · dsimp only
        rw [ite_eq_right_iff.mpr fun h => absurd (hpi h) (by decide)]
        simp only [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, ↓reduceIte]
        rfl,
    fun a ha => by
      have hne : a ≠ sp + 5 := by
        simp only [Block.mem_footprint, Block.Owns, zero_add] at ha
        omega
      simp only [hne, ↓reduceIte],
    by simp only [↓reduceIte]⟩

private example :
    ∃ (rAux C_bd : ℕ) (extra : ℕ → ℕ)
      (P' : Cslib.WordRAM.SubroutineCode .standard (8 + rAux) 3) (w M : ℕ)
      (C' : WordRAM.StateTransitionImpl P' stfPopSpec w 0 (Fin.append Fin.elim0 ![0, 3, w]) 5)
      (y : Data (8 + rAux)),
      ¬P'.allocSpan.ReadsWidth ∧ ¬P'.initSetup.ReadsWidth ∧ ¬P'.code.ReadsWidth ∧
        ((extra 3 : ℕ) : ℝ) ≤ (C_bd : ℝ) * (max M 1 : ℝ) ^ (1 / 2 : ℝ) ∧
        C'.decode () y.regs = some 2 ∧ y.regs P'.output = 2 ∧ y.mem (C'.space + 5) = 99 := by
  obtain ⟨rAux, aMax, wMin, _, C_bd, _, tabW, extra, _, P', hpf, hpi, _, hpout, hnw1, hnw2, hnw3,
    htab, hbd, helim⟩ := elimFriendly_space_stateTransition stfPopFam stfPopRaw
      ⟨trivial, trivial, trivial⟩ (fun j => j.elim0) 1 (δ := 1 / 2) (by norm_num)
  obtain ⟨hw4, hlog, haw, hfit, htw, _, _⟩ := stfPop_env P' 0 (htab 3) hpf (hpi fun a => a.elim0)
  let w := max (max 7 wMin) (max (aMax * 3) (extra 3 + 2))
  obtain ⟨⟨C, hsp, _, _, _, _, _, hdec0, hdi, hds⟩⟩ :=
    stfPopDetImpl (w := w) (tabW := 0 + tabW 3) hw4
    (by simpa only [zero_add] using htw)
  obtain ⟨C', _, _, _, _, _, _, hdec_eq, _⟩ := helim (base := 0) C haw (hsp ▸ hfit) hdi hds
  obtain ⟨_, _, _, _, _, hout, x0, hx0, hf0, hp0, hz0, hs0⟩ :=
    stfPop_env P' C'.space (htab 3) hpf (hpi fun a => a.elim0)
  obtain ⟨x1, hx1, hm1, hb1, hf1, hp1⟩ := C'.span_exec hx0 hf0 hp0
  obtain ⟨x2, _, _, hr2, _, hm2⟩ := C'.setup_exec (hx1.bounded hx0) hb1 hf1 hp1
    (fun a ha => (congrFun hm1 a).trans (hz0 a ha))
  let x2' : Data (8 + rAux) :=
    ⟨fun i => if P'.input i then C'.encode () i else x2.regs i, x2.mem⟩
  have hr2' : C'.rep 5 x2' := C'.rep_supported (x := x2) (x' := x2')
    (fun i hi => by simp only [x2', hi, Bool.false_eq_true, ↓reduceIte]) (fun _ _ => rfl)
    ⟨fun i => by
      dsimp only [x2']
      split_ifs with hi
      · exact C'.arguments_fit (s := 5) () trivial i hi
      · exact (C'.bounded hr2).1 i, (C'.bounded hr2).2⟩ hr2
  obtain ⟨y, _, _, _, _, hst, hdec, _, hmy, _⟩ :=
    C'.step_exec () hr2' trivial (C'.encode_matches () x2.regs)
  have hpc : popcountBitOp 3 ⟨5 % 8, by decide⟩ = 2 := by decide
  have hna : ¬stfPopRaw.allocSpan.ReadsWidth := by
    rintro (h | h | h) <;> cases h
  have hdec2 : C'.decode () y.regs = some 2 := by
    rcases Prod.mk.inj hst with ⟨_, hw1⟩
    rw [hw1, hpc] at hdec
    exact hdec
  exact ⟨rAux, C_bd, extra, P', w, 2 ^ w, C', y,
    hnw1 hna, hnw2 hna (by rintro (h | h) <;> cases h),
    hnw3 (by rintro (h | h | h) <;> cases h),
    (hbd ((by omega : 3 ≤ w).trans hlog)).1, hdec2, by
      have h' := hdec2
      rw [hdec_eq] at h'
      dsimp only at h'
      rw [hdec0] at h'
      exact hpout.symm ▸ Option.some.inj h',
    by rw [hmy _ hout, hm2 _ hout, congrFun hm1, hs0]⟩

private example :
    ∃ (rAux : ℕ) (P' : Cslib.WordRAM.SubroutineCode .standard (8 + rAux) 3) (w : ℕ)
      (C' : Randomized.StateTransitionImpl P' stfPopSpec w 0 (Fin.append Fin.elim0 ![0, 3, w]) 5)
      (q : Data (8 + rAux)),
      C'.decode () q.regs = some 2 ∧ q.regs P'.output = 2 ∧ q.mem (C'.space + 5) = 99 := by
  obtain ⟨rAux, aMax, wMin, _, _, _, tabW, extra, _, P', hpf, hpi, _, hpout, _, _, _, htab, _,
    helim⟩ := elimFriendly_space_randStateTransition stfPopFam stfPopRaw
      ⟨trivial, trivial, trivial⟩ (fun j => j.elim0) 1 (δ := 1 / 2) (by norm_num)
  obtain ⟨hw4, _, haw, hfit, htw, _, _⟩ := stfPop_env P' 0 (htab 3) hpf (hpi fun a => a.elim0)
  let w := max (max 7 wMin) (max (aMax * 3) (extra 3 + 2))
  have htw0 : Fits w (0 + tabW 3 + 1) := by simpa only [zero_add] using htw
  obtain ⟨⟨C, hsp, _, _, _, _, _, hdec0, hdi, hds⟩⟩ :=
    stfPopDetImpl (w := w) (tabW := 0 + tabW 3) hw4 htw0
  obtain ⟨C', _, _, _, _, _, _, _, _, _, _, hdec_eq, _⟩ := helim (base := 0) C.toRandomized haw
    (by
      rw [show C.toRandomized.space = C.space from rfl, hsp]
      exact hfit) hdi.toRandomized hds.toRandomized
  obtain ⟨_, _, _, _, _, hout, x0, hx0, hf0, hp0, hz0, hs0⟩ :=
    stfPop_env P' C'.space (htab 3) hpf (hpi fun a => a.elim0)
  obtain ⟨x1, hx1, hm1, hb1, hf1, hp1⟩ := C'.span_exec hx0 hf0 hp0
  obtain ⟨ν₀, _, hs₀, hsp₀⟩ := C'.setup_exec (hx1.bounded hx0) hb1 hf1 hp1
    (fun a ha => (congrFun hm1 a).trans (hz0 a ha))
  let prep (d : Data (8 + rAux)) : Data (8 + rAux) :=
    ⟨fun i => if P'.input i then C'.encode () i else d.regs i, d.mem⟩
  obtain ⟨μs, _, hst, _, _, _⟩ := C'.step_exec () (ν₀.map fun p => ⟨p.1, 5, prep p.2⟩)
    (fun _ => ⟨5, fun _ h => let ⟨_, _, he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      he ▸ rfl⟩)
    (fun θ' => by simpa only [PMF.map_comp, Function.comp_def] using hs₀ θ')
    (fun _ h => by
      obtain ⟨p, hp, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      obtain ⟨_, hr, _, _⟩ := hsp₀ p hp
      refine ⟨trivial, C'.rep_supported (x := p.2) (x' := prep p.2)
        (fun i hi => by simp only [prep, hi, Bool.false_eq_true, ↓reduceIte]) (fun _ _ => rfl)
        ⟨fun i => by
          dsimp only [prep]
          split_ifs with hi
          · exact C'.arguments_fit (s := 5) () trivial i hi
          · exact (C'.bounded hr).1 i, (C'.bounded hr).2⟩ hr, C'.encode_matches () p.2.regs⟩)
  obtain ⟨p0, hp0m⟩ := ν₀.support_nonempty
  obtain ⟨q, hqm⟩ := (μs ⟨p0.1, 5, prep p0.2⟩).support_nonempty
  obtain ⟨_, ha, hdec, _, hmy⟩ :=
    (hst _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨p0, hp0m, rfl⟩)).2 q hqm
  dsimp only at ha
  obtain ⟨_, _, _, hm2⟩ := hsp₀ p0 hp0m
  have hpc : popcountBitOp 3 ⟨5 % 8, by decide⟩ = 2 := by decide
  have hdec2 : C'.decode () q.data.regs = some 2 := by
    rcases Prod.mk.inj ha with ⟨_, hw1⟩
    rw [hw1, hpc] at hdec
    exact hdec
  exact ⟨rAux, P', w, C', q.data, hdec2, by
      have h' := hdec2
      rw [hdec_eq] at h'
      dsimp only [WordRAM.StateTransitionImpl.toRandomized] at h'
      rw [hdec0] at h'
      exact hpout.symm ▸ Option.some.inj h',
    by rw [hmy _ hout, hm2 _ hout, congrFun hm1, hs0]⟩

end Cslib.DataStructure.WordRAM.FourRussians
