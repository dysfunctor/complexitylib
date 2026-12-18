/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Quantum.Basic
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WordRAMTISP.Basic
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fair-coin `PrTISP_RAM` and elementary CRT doubling sign-recovery engine

Defines fair-coin unbounded-error probabilistic random-access time–space (`FairPrTISP_RAM`,
`FairPrTIME_RAM`), proves the exact dyadic path-count identity `2 ^ T * randAcceptProb =
∑ fairPathCount`, and establishes the elementary Chinese Remainder Theorem and dyadic doubling
sign-recovery engine (Chebyshev prime-product lower bound, CRT circle identity, primitive-root
discrete-log product formula, and dyadic band sign recovery) used by `ArithmeticNepomnjascii`
[Gill1977], [vanMelkebeekWatson2012], [AllenderBuhrmanKouckyVanMelkebeekRonneburger2006].

## Fair-coin model scope

General `Cslib.WordRAM` `Instr.rand dst src` draws uniformly from `{0, …, regs src}` for any
`w`-bit word `regs src < 2 ^ w`, which over `T` steps can generate denominators
`lcm(1, …, 2 ^ w) = 2 ^ (Θ(2 ^ w))` exceeding `T` bits when `T < 2 ^ w`. Restricting every
executed `Instr.rand dst src` to fair coins (`regs src = 1`, the textbook model of [Gill1977]
and [vanMelkebeekWatson2012], and the exact output of `BQTISP_RAM_subset_PrTISP_RAM`) gives
exact dyadic denominator `2 ^ T`.

## References

* [E. Allender, H. Buhrman, M. Koucký, D. van Melkebeek, D. Ronneburger, *Power from random
  strings*][AllenderBuhrmanKouckyVanMelkebeekRonneburger2006]
* [J. Gill, *Computational complexity of probabilistic Turing machines*][Gill1977]
* [D. van Melkebeek, T. Watson, *Time-Space Efficient Simulations of Quantum
  Computations*][vanMelkebeekWatson2012]
-/

public section

/-! ### Section 1: Fair-coin `PrTISP_RAM` and exact integer path counts -/

namespace Cslib.WordRAM

open Cslib.Probability
open scoped ENNReal

variable {B : Basis} {r : ℕ}

/-- Every `Instr.rand dst src` executed along any supported path of `runRand w p T cfg` draws a
fair coin (`s.data.regs src = 1`). -/
@[expose] def RandFairCoins (w : ℕ) (p : Program B r) : ℕ → RandCfg r → Prop
  | 0, _ => True
  | T + 1, cfg =>
    (match cfg with
     | .running s =>
       match p[s.pc]? with
       | some (.rand _ src) => s.data.regs src = 1
       | _ => True
     | _ => True) ∧
    ∀ cfg' ∈ (stepRand w p cfg).support, RandFairCoins w p T cfg'

namespace RandFairCoins

/-- A halted configuration trivially satisfies `RandFairCoins` at any horizon. -/
theorem halted (w T : ℕ) (p : Program B r) (v : ℕ) (d : Data r) :
    RandFairCoins w p T (.halted v d) := by
  induction T with
  | zero => trivial
  | succ T ih =>
    refine ⟨trivial, fun cfg' hmem => ?_⟩
    rw [stepRand_halted] at hmem
    cases OracleComp.eq_of_mem_supportWith_pure hmem
    exact ih

/-- A faulted configuration trivially satisfies `RandFairCoins` at any horizon. -/
theorem faulted (w T : ℕ) (p : Program B r) :
    RandFairCoins w p T .faulted := by
  induction T with
  | zero => trivial
  | succ T ih =>
    refine ⟨trivial, fun cfg' hmem => ?_⟩
    rw [stepRand_faulted] at hmem
    cases OracleComp.eq_of_mem_supportWith_pure hmem
    exact ih

/-- Additive composition of fair-coin randomized runs. -/
theorem add {w T₁ T₂ : ℕ} {p : Program B r} {cfg : RandCfg r}
    (h₁ : RandFairCoins w p T₁ cfg)
    (h₂ : ∀ cfg' ∈ (runRand w p T₁ cfg).support, RandFairCoins w p T₂ cfg') :
    RandFairCoins w p (T₁ + T₂) cfg := by
  induction T₁ generalizing cfg with
  | zero =>
    rw [Nat.zero_add]
    exact h₂ cfg (by rw [runRand_zero]; rfl)
  | succ T₁ ih =>
    rw [Nat.succ_add]
    refine ⟨h₁.1, fun cfg' hmem => ih (h₁.2 cfg' hmem) fun cfg'' hmem'' => h₂ cfg'' ?_⟩
    rw [runRand_succ]
    exact OracleComp.mem_supportWith_bind_iff.mpr ⟨cfg', hmem, hmem''⟩

/-- Increasing the horizon preserves `RandFairCoins` once every path has halted within `T`. -/
theorem of_randHaltsWithin {w T T' : ℕ} {p : Program B r} {s : State r}
    (hfair : RandFairCoins w p T (.running s)) (hhalt : RandHaltsWithin w p s T) (hT : T ≤ T') :
    RandFairCoins w p T' (.running s) := by
  obtain ⟨k, rfl⟩ : ∃ k, T' = T + k := ⟨T' - T, by omega⟩
  refine hfair.add fun cfg' hmem => ?_
  obtain ⟨v, d, rfl⟩ := hhalt cfg' hmem
  exact halted w k p v d

end RandFairCoins

private theorem RandFairCoins.step_of_ne_rand {w m : ℕ} {p : Program B r} {s u : State r}
    (h : Runs w p s u m) (hfair : RandFairCoins w p m (.running s))
    (hne : ∀ dst src, p[u.pc]? ≠ some (.rand dst src)) :
    RandFairCoins w p (m + 1) (.running s) := by
  refine hfair.add fun cfg' hmem => ?_
  rw [runRand_eq_pure_running_of_runs h] at hmem
  cases OracleComp.eq_of_mem_supportWith_pure hmem
  refine ⟨?_, fun _ _ => trivial⟩
  dsimp only
  cases hp : p[u.pc]? with
  | none => trivial
  | some ins =>
    cases ins with
    | rand dst src => exact absurd hp (hne dst src)
    | op _ | jump _ | branch _ _ | halt _ => trivial

/-- A deterministic continuing run never executes `Instr.rand`, hence satisfies `RandFairCoins`. -/
theorem Runs.randFairCoins {w m : ℕ} {p : Program B r} {s t : State r}
    (h : Runs w p s t m) : RandFairCoins w p m (.running s) := by
  induction h with
  | refl => trivial
  | @tail u v n hru hstep ih =>
    exact ih.step_of_ne_rand hru fun _ _ hp => absurd ((step_rand hp).symm.trans hstep) (by simp)

/-- A deterministic halting run satisfies `RandFairCoins` over the full `m + 1`-step execution. -/
theorem Runs.randFairCoins_of_halt {w m : ℕ} {p : Program B r} {s t : State r} {v : ℕ}
    (h : Runs w p s t m) (hhalt : step w p t = .halt v) :
    RandFairCoins w p (m + 1) (.running s) :=
  h.randFairCoins.step_of_ne_rand h fun _ _ hp => absurd ((step_rand hp).symm.trans hhalt) (by simp)

/-- Deterministic single-step transition of a fair-coin word-RAM program driven by coin `b`.
Non-`rand` instructions and absorbing configurations ignore `b`; `Instr.rand dst src` writes
`b.toNat` to `dst` when `Fits w 1` (and faults otherwise). -/
@[expose] def fairBranch (w : ℕ) (p : Program B r) (u : RandCfg r) (b : Bool) : RandCfg r :=
  match u with
  | .running s =>
    match p[s.pc]? with
    | some (.rand dst _) =>
      if Fits w 1 then .running ⟨s.pc + 1, s.data.set dst b.toNat⟩ else .faulted
    | _ => .ofOutcome s.data (step w p s)
  | cfg => cfg

/-- Exact single-step integer transition weight in `{0, 1, 2}`: `2` for deterministic/absorbing
transitions and `1` for each branch of a fair coin flip. -/
@[expose] noncomputable def fairStepWeight (w : ℕ) (p : Program B r) (u v : RandCfg r) : ℕ :=
  (@ite _ (fairBranch w p u false = v) (Classical.propDecidable _) 1 0) +
  (@ite _ (fairBranch w p u true = v) (Classical.propDecidable _) 1 0)

theorem fairStepWeight_le_two (w : ℕ) (p : Program B r) (u v : RandCfg r) :
    fairStepWeight w p u v ≤ 2 := by
  unfold fairStepWeight
  split_ifs <;> omega

/-- Clocked `T`-step deterministic execution of a fair-coin word RAM along coin tape `c`. -/
@[expose] def fairRunCoins (w : ℕ) (p : Program B r) :
    (T : ℕ) → RandCfg r → (Fin T → Bool) → RandCfg r
  | 0, u, _ => u
  | T + 1, u, c =>
    fairRunCoins w p T (fairBranch w p u (c 0)) (fun i => c i.succ)

/-- Exact `T`-step integer path count from `u` to `v` over all `2 ^ T` coin tapes. -/
@[expose] noncomputable def fairPathCount (w : ℕ) (p : Program B r) (T : ℕ)
    (u v : RandCfg r) : ℕ :=
  (@Finset.filter (Fin T → Bool) (fun c => fairRunCoins w p T u c = v)
    (fun _ => Classical.propDecidable _) Finset.univ).card

theorem fairPathCount_le_two_pow (w : ℕ) (p : Program B r) (T : ℕ) (u v : RandCfg r) :
    fairPathCount w p T u v ≤ 2 ^ T := by
  unfold fairPathCount
  calc _ ≤ (Finset.univ : Finset (Fin T → Bool)).card :=
        Finset.card_le_card (@Finset.filter_subset _ _ (fun _ => Classical.propDecidable _) _)
    _ = 2 ^ T := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem fairPathCount_one_eq_weight (w : ℕ) (p : Program B r) (u v : RandCfg r) :
    fairPathCount w p 1 u v = fairStepWeight w p u v := by
  unfold fairPathCount fairStepWeight
  let d1 : DecidablePred (fun c : Fin 1 → Bool => fairRunCoins w p 1 u c = v) :=
    fun _ => Classical.propDecidable _
  let d2 : DecidablePred (fun b : Bool => fairBranch w p u b = v) :=
    fun _ => Classical.propDecidable _
  let e : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun c => c 0
      invFun := fun b _ => b
      left_inv := fun c => funext fun i => by fin_cases i; rfl
      right_inv := fun _ => rfl }
  have hbij : (@Finset.filter _ (fun c : Fin 1 → Bool => fairRunCoins w p 1 u c = v) d1
        Finset.univ).card =
      (@Finset.filter _ (fun b : Bool => fairBranch w p u b = v) d2 Finset.univ).card := by
    refine Finset.card_bij (fun c _ => e c) ?_ ?_ ?_
    · intro c hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩
    · intro c₁ _ c₂ _ h; exact e.injective h
    · intro b hb
      refine ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩,
        e.apply_symm_apply b⟩
  have hcard : (@Finset.filter _ (fun b : Bool => fairBranch w p u b = v) d2 Finset.univ).card =
      (@ite _ (fairBranch w p u false = v) (Classical.propDecidable _) 1 0) +
      (@ite _ (fairBranch w p u true = v) (Classical.propDecidable _) 1 0) := by
    have huniv : (Finset.univ : Finset Bool) = {false, true} := by ext b; cases b <;> simp
    rw [huniv]
    by_cases h0 : fairBranch w p u false = v <;> by_cases h1 : fairBranch w p u true = v <;>
      simp [d2, h0, h1, Finset.filter_insert, Finset.filter_singleton]
  exact hbij.trans hcard

private theorem stepRand_eval_eq_fairBranch {w : ℕ} {p : Program B r} {u : RandCfg r}
    (hfair : match u with
      | .running s => match p[s.pc]? with | some (.rand _ src) => s.data.regs src = 1 | _ => True
      | _ => True) :
    (stepRand w p u).eval = (PMF.uniformOfFintype Bool).map (fairBranch w p u) := by
  have hconst (c : RandCfg r) : PMF.pure c = (PMF.uniformOfFintype Bool).map (fun _ => c) := by
    ext x
    rw [PMF.pure_apply, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
    split_ifs
    · exact (ENNReal.inv_two_add_inv_two).symm
    · simp
  cases u with
  | halted v d =>
    rw [stepRand_halted, ProbComp.eval_pure]
    exact hconst (.halted v d)
  | faulted =>
    rw [stepRand_faulted, ProbComp.eval_pure]
    exact hconst .faulted
  | running s =>
    cases hpc : p[s.pc]? with
    | none =>
      rw [stepRand_none hpc, ProbComp.eval_pure]
      have hf : fairBranch w p (.running s) = fun _ => .faulted := by
        funext b; simp [fairBranch, hpc, step, RandCfg.ofOutcome]
      rw [hf]; exact hconst .faulted
    | some ins =>
      cases ins with
      | rand dst src =>
        simp only [hpc] at hfair
        by_cases hfit : Fits w 1
        · have hfit' : Fits w (s.data.regs src) := hfair ▸ hfit
          have hf : fairBranch w p (.running s) =
              fun b => .running ⟨s.pc + 1, s.data.set dst b.toNat⟩ :=
            funext fun b => by simp [fairBranch, hpc, hfit]
          rw [stepRand_rand_of_fits hpc hfit', ProbComp.eval_bind, hfair, ProbComp.eval_unifFin, hf]
          ext cfg
          simp only [ProbComp.eval_pure, PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply,
            PMF.pure_apply, Fintype.card_fin, Fintype.card_bool, Nat.cast_ofNat]
          rw [tsum_fintype, tsum_fintype, Fin.sum_univ_two, Fintype.sum_bool]
          simp only [Fin.val_zero, Fin.val_one, Bool.toNat_false, Bool.toNat_true,
            mul_ite, mul_one, mul_zero, one_add_one_eq_two, Nat.cast_ofNat]
          rw [add_comm]
        · have hfit' : ¬Fits w (s.data.regs src) := hfair ▸ hfit
          rw [stepRand_rand_of_not_fits hpc hfit', ProbComp.eval_pure]
          have hf : fairBranch w p (.running s) = fun _ => .faulted := by
            funext b; simp [fairBranch, hpc, hfit]
          rw [hf]; exact hconst .faulted
      | op _ | jump _ | branch _ _ | halt _ =>
        rw [stepRand_eq_ofOutcome_of_ne_rand (by simp [hpc]), ProbComp.eval_pure]
        have hf : fairBranch w p (.running s) = fun _ => .ofOutcome s.data (step w p s) := by
          funext b; simp [fairBranch, hpc]
        rw [hf]; exact hconst _

theorem fairBranch_mem_support {w : ℕ} {p : Program B r} {u : RandCfg r}
    (hfair : match u with
      | .running s => match p[s.pc]? with | some (.rand _ src) => s.data.regs src = 1 | _ => True
      | _ => True) (b : Bool) :
    fairBranch w p u b ∈ (stepRand w p u).support := by
  rw [← ProbComp.support_eval, stepRand_eval_eq_fairBranch hfair, PMF.support_map]
  exact ⟨b, by simp, rfl⟩

/-- Under `RandFairCoins`, `T`-step `runRand` has the exact same distribution as running
`fairRunCoins` on a uniform coin tape `Fin T → Bool`. -/
private theorem eval_runRand_eq_map_fairRunCoins {w T : ℕ} {p : Program B r} {u : RandCfg r}
    (hfair : RandFairCoins w p T u) :
    (runRand w p T u).eval =
      (PMF.uniformOfFintype (Fin T → Bool)).map (fairRunCoins w p T u) := by
  induction T generalizing u with
  | zero =>
    rw [runRand_zero, ProbComp.eval_pure]
    ext cfg
    rw [PMF.pure_apply, PMF.map_apply, tsum_fintype]
    simp only [fairRunCoins, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
      pow_zero, Nat.cast_one, inv_one]
    have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext i; exact Fin.elim0 i
    rw [huniv, Finset.sum_singleton]
    by_cases h : cfg = u <;> simp [h]
  | succ T ih =>
    rw [runRand_succ, ProbComp.eval_bind, stepRand_eval_eq_fairBranch hfair.1, PMF.bind_map]
    have hcongr : ∀ b : Bool,
        (runRand w p T (fairBranch w p u b)).eval =
        (PMF.uniformOfFintype (Fin T → Bool)).map
          (fairRunCoins w p T (fairBranch w p u b)) :=
      fun b => ih (hfair.2 _ (fairBranch_mem_support hfair.1 b))
    have hfun : (fun a => (runRand w p T a).eval) ∘ fairBranch w p u =
        fun b => (PMF.uniformOfFintype (Fin T → Bool)).map
          (fairRunCoins w p T (fairBranch w p u b)) :=
      funext hcongr
    rw [hfun]
    let e : (Bool × (Fin T → Bool)) ≃ (Fin (T + 1) → Bool) :=
      { toFun := fun q i => Fin.cases q.1 q.2 i
        invFun := fun c => (c 0, fun i => c i.succ)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
        right_inv := fun c => funext fun i => by
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl }
    ext cfg
    simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_bool,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [tsum_fintype, tsum_fintype]
    simp_rw [tsum_fintype, Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ⟨b, c⟩ _ => ?_
    simp only [e, Equiv.coe_fn_mk, fairRunCoins, Fin.cases_zero, Fin.cases_succ,
      mul_ite, mul_zero, pow_succ']
    rw [ENNReal.mul_inv (a := (2 : ℝ≥0∞)) (b := (2 : ℝ≥0∞) ^ T) (Or.inl (by simp))
      (Or.inl (by simp))]
    by_cases h : cfg = fairRunCoins w p T (fairBranch w p u b) c <;> simp [h]

/-- Exact dyadic acceptance count: under `RandFairCoins`, `2 ^ T * randAcceptProb w p T input`
equals the number of coin tapes `c : Fin T → Bool` that halt with output `1`. -/
theorem two_pow_mul_randAcceptProb_eq_card_fairRunCoins {w T : ℕ} {p : Program B r}
    {input : List ℕ} (hfair : RandFairCoins w p T (.running (.init input))) :
    (2 : ℝ) ^ T * randAcceptProb w p T input =
      ((Finset.univ.filter fun c : Fin T → Bool =>
        (fairRunCoins w p T (.running (.init input)) c).isAccept = true).card : ℝ) := by
  unfold randAcceptProb evalRand
  rw [eval_runRand_eq_map_fairRunCoins hfair, PMF.map_comp, PMF.map_apply]
  rw [tsum_fintype]
  simp only [Function.comp_apply, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hsum :
      (∑ c : Fin T → Bool, if true = (fairRunCoins w p T (.running (.init input)) c).isAccept then
        ((2 : ℝ≥0∞) ^ T)⁻¹ else 0) =
      ((Finset.univ.filter fun c : Fin T → Bool =>
        (fairRunCoins w p T (.running (.init input)) c).isAccept = true).card : ℝ≥0∞) *
      ((2 : ℝ≥0∞) ^ T)⁻¹ := by
    rw [← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun c : Fin T → Bool =>
        true = (fairRunCoins w p T (.running (.init input)) c).isAccept) =
        (Finset.univ.filter fun c : Fin T → Bool =>
          (fairRunCoins w p T (.running (.init input)) c).isAccept = true) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ← mul_assoc, mul_comm ((2 : ℝ) ^ T), mul_assoc,
    mul_inv_cancel₀ (by positivity), mul_one]

/-- Exact dyadic path-count identity: under `RandFairCoins`, `2 ^ T * randAcceptProb w p T input`
equals the sum of `fairPathCount` over all supported accepting configurations. -/
theorem two_pow_mul_randAcceptProb_eq_sum_fairPathCount {w T : ℕ} {p : Program B r}
    {input : List ℕ} (hfair : RandFairCoins w p T (.running (.init input))) :
    letI := Classical.decEq (RandCfg r)
    let accSet := (Finset.univ.image (fairRunCoins w p T (.running (.init input)))).filter
      fun v => v.isAccept = true
    (2 : ℝ) ^ T * randAcceptProb w p T input =
      (∑ v ∈ accSet, fairPathCount w p T (.running (.init input)) v : ℕ) := by
  let _ := Classical.decEq (RandCfg r)
  rw [two_pow_mul_randAcceptProb_eq_card_fairRunCoins hfair]
  norm_cast
  let f : (Fin T → Bool) → RandCfg r := fairRunCoins w p T (.running (.init input))
  let S := Finset.univ.filter fun c : Fin T → Bool => (f c).isAccept = true
  let accSet := (Finset.univ.image f).filter fun v => v.isAccept = true
  have hpart : S.card = ∑ v ∈ accSet, (S.filter fun c => f c = v).card := by
    refine Finset.card_eq_sum_card_fiberwise fun c hc => ?_
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩, (Finset.mem_filter.mp hc).2⟩
  rw [hpart]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv_acc : v.isAccept = true := (Finset.mem_filter.mp hv).2
  unfold fairPathCount
  have hset : S.filter (fun c => f c = v) =
      @Finset.filter (Fin T → Bool) (fun c => f c = v) (fun _ => Classical.propDecidable _)
        Finset.univ := by
    ext c
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hfc; rw [hfc]; exact hv_acc
  exact congrArg Finset.card hset

/-- Exact strict-majority equivalence: under `RandFairCoins`, `1 / 2 < randAcceptProb w p T input`
iff `2 ^ T < 2 * acceptingCount`. -/
theorem half_lt_randAcceptProb_iff_fairPathCount {w T : ℕ} {p : Program B r}
    {input : List ℕ} (hfair : RandFairCoins w p T (.running (.init input))) :
    (1 / 2 : ℝ) < randAcceptProb w p T input ↔
      2 ^ T < 2 * (Finset.univ.filter fun c : Fin T → Bool =>
        (fairRunCoins w p T (.running (.init input)) c).isAccept = true).card := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  have hmul : (1 / 2 : ℝ) < randAcceptProb w p T input ↔
      (2 : ℝ) ^ T < 2 * ((2 : ℝ) ^ T * randAcceptProb w p T input) := by
    constructor
    · intro h
      have h1 : (2 : ℝ) ^ T * (1 / 2 : ℝ) < (2 : ℝ) ^ T * randAcceptProb w p T input :=
        mul_lt_mul_of_pos_left h hpos
      linarith
    · intro h
      have h1 : (2 : ℝ) ^ T * (1 / 2 : ℝ) < (2 : ℝ) ^ T * randAcceptProb w p T input := by
        linarith
      exact lt_of_mul_lt_mul_left h1 hpos.le
  rw [hmul, two_pow_mul_randAcceptProb_eq_card_fairRunCoins hfair]
  exact_mod_cast Iff.rfl

end Cslib.WordRAM

namespace Cslib.Complexity

open Cslib.WordRAM

variable {B : Basis} {r : ℕ} {α : Type} {enc : α ↪ List Bool}

/-- Fair-coin variant of `PrRAMDecidesInTimeAndSpace`: every `Instr.rand dst src` executed along
any supported path draws a fair coin (`regs src = 1`). -/
@[expose] def FairPrRAMDecidesInTimeAndSpace (p : Program B r) (encode : ℕ → α → List ℕ)
    (A : Set α) (time space : α → ℕ → ℕ) (allowed : α → ℕ → Prop) : Prop :=
  ∀ a w, allowed a w → InputFits w (encode w a) →
    ∃ W : Finset ℕ,
      RandHaltsWithin w p (.init (encode w a)) (time a w) ∧
      RandRunsInWriteSet w p W (time a w) (.running (.init (encode w a))) ∧
      RandFairCoins w p (time a w) (.running (.init (encode w a))) ∧
      W.card ≤ space a w ∧
      (a ∈ A ↔ (1 / 2 : ℝ) < randAcceptProb w p (time a w) (encode w a))

/-- **Fair-coin unbounded-error probabilistic random-access time–space (`FairPrTISP_RAM`).**
Problems decided by strict majority by a fixed word-RAM program over basis `B` using only fair
coins (`regs src = 1` on every executed `.rand dst src`), within `c * t n + c` instructions and
at most `c * s n + c` written words at every word width `w ≥ logWidth k n`. -/
@[expose, nolint defsWithUnderscore] def FairPrTISP_RAM (B : Basis) (enc : α ↪ List Bool)
    (t s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ c k, 0 < k ∧ ∃ (r : ℕ) (p : Program B r),
    FairPrRAMDecidesInTimeAndSpace p (fun _ a => (enc a).map Bool.toNat) A
      (fun a _ => c * t (enc a).length + c)
      (fun a _ => c * s (enc a).length + c)
      (fun a w => logWidth k (enc a).length ≤ w) ∧
    InputAdmissible (fun _ a => (enc a).map Bool.toNat)
      (fun a w => logWidth k (enc a).length ≤ w)}

/-- **Fair-coin unbounded-error probabilistic random-access time (`FairPrTIME_RAM`).** -/
@[expose, nolint defsWithUnderscore] def FairPrTIME_RAM (B : Basis) (enc : α ↪ List Bool)
    (t : ℕ → ℕ) : Set (Set α) :=
  FairPrTISP_RAM B enc t t

/-- Every fair-coin probabilistic random-access time–space language belongs to `PrTISP_RAM`. -/
theorem FairPrTISP_RAM_subset_PrTISP_RAM {t s : ℕ → ℕ} :
    FairPrTISP_RAM B enc t s ⊆ PrTISP_RAM B enc t s := by
  rintro A ⟨c, k, hk, r, p, hp, hadm⟩
  refine ⟨c, k, hk, r, p, fun a w hw hfit => ?_, hadm⟩
  obtain ⟨W, hhalt, hW, _, hcard, hiff⟩ := hp a w hw hfit
  exact ⟨W, hhalt, hW, hcard, hiff⟩

/-- Canonical deterministic random-access time–space (`RAMTISP`) embeds into `FairPrTISP_RAM`. -/
theorem RAMTISP_subset_FairPrTISP_RAM {t s : ℕ → ℕ} :
    RAMTISP B enc t s ⊆ FairPrTISP_RAM B enc t s := by
  rintro A ⟨c, k, hk, r, p, hp, hadm⟩
  refine ⟨c, k, hk, r, p, fun a w hw hfit => ?_, hadm⟩
  obtain ⟨v, n, W, ⟨t_end, m, hrun, hhalt, rfl⟩, hn, hcard, -, hiff⟩ := hp a w hw hfit
  obtain ⟨hrh, hW, hacc⟩ := hrun.toRand_of_halt hhalt hn
  exact ⟨W, hrh.mono hn, hW, (hrun.runs.randFairCoins_of_halt hhalt).of_randHaltsWithin hrh hn,
    hcard, hiff.symm.trans hacc.symm⟩

/-- `FairPrTISP_RAM` is monotone in time and space up to affine scaling. -/
theorem FairPrTISP_RAM_mono_of_le_mul_add {t₁ t₂ s₁ s₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (hs : ∀ n, s₁ n ≤ C * s₂ n + C) :
    FairPrTISP_RAM B enc t₁ s₁ ⊆ FairPrTISP_RAM B enc t₂ s₂ := by
  rintro A ⟨c, k, hk, r, p, hp, hadm⟩
  refine ⟨c * C + c, k, hk, r, p, fun a w hw hfit => ?_, hadm⟩
  obtain ⟨W, hhalt, hW, hfair, hcard, hiff⟩ := hp a w hw hfit
  have htle : c * t₁ (enc a).length + c ≤ (c * C + c) * t₂ (enc a).length + (c * C + c) := by
    nlinarith [ht (enc a).length]
  refine ⟨W, hhalt.mono htle, hW.of_randHaltsWithin hhalt htle,
    hfair.of_randHaltsWithin hhalt htle, hcard.trans (by nlinarith [hs (enc a).length]), ?_⟩
  rwa [randAcceptProb_eq_of_randHaltsWithin hhalt htle]

/-- `FairPrTISP_RAM` is monotone in `t` and `s`. -/
theorem FairPrTISP_RAM_mono {t₁ t₂ s₁ s₂ : ℕ → ℕ}
    (ht : ∀ n, t₁ n ≤ t₂ n) (hs : ∀ n, s₁ n ≤ s₂ n) :
    FairPrTISP_RAM B enc t₁ s₁ ⊆ FairPrTISP_RAM B enc t₂ s₂ :=
  FairPrTISP_RAM_mono_of_le_mul_add (C := 1) (fun n => by have := ht n; omega)
    (fun n => by have := hs n; omega)

/-! ### Section 2: Elementary CRT and dyadic doubling sign-recovery engine -/

/-- All odd primes at most `Y`. -/
@[expose] def oddPrimesUpTo (Y : ℕ) : Finset ℕ :=
  (Finset.Icc 3 Y).filter Nat.Prime

/-- Product of all odd primes at most `Y`. -/
@[expose] def oddPrimorial (Y : ℕ) : ℕ :=
  ∏ p ∈ oddPrimesUpTo Y, p

theorem oddPrimorial_pos (Y : ℕ) : 0 < oddPrimorial Y :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos

private theorem two_mul_oddPrimorial_eq_primorial {Y : ℕ} (hY : 2 ≤ Y) :
    2 * oddPrimorial Y = primorial Y := by
  unfold oddPrimorial oddPrimesUpTo primorial
  have h2mem : 2 ∈ (Finset.range (Y + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hset : ((Finset.range (Y + 1)).filter Nat.Prime).erase 2 =
      (Finset.Icc 3 Y).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hne, hlt, hp⟩
      have := hp.two_le
      exact ⟨⟨by omega, by omega⟩, hp⟩
    · rintro ⟨⟨h3, hle⟩, hp⟩
      exact ⟨by omega, by omega, hp⟩
  rw [← hset]
  exact Finset.mul_prod_erase _ (fun p => p) h2mem

private theorem centralBinom_le_pow_sqrt_mul_primorial (m : ℕ) (hm : 0 < m) :
    m.centralBinom ≤ (2 * m) ^ Nat.sqrt (2 * m) * primorial (2 * m) := by
  let f : ℕ → ℕ := fun x => x ^ m.centralBinom.factorization x
  let S := (Finset.range (2 * m + 1)).filter Nat.Prime
  have hS : ∏ x ∈ S, f x = ∏ x ∈ Finset.range (2 * m + 1), f x := by
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    by_contra hp
    exact h (by simp [f, Nat.factorization_eq_zero_of_not_prime m.centralBinom hp])
  rw [← Nat.prod_pow_factorization_centralBinom m, ← hS,
    ← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * m))]
  refine Nat.mul_le_mul ?_ ?_
  · refine (Finset.prod_le_prod fun p _ =>
        (Nat.pow_factorization_choose_le (by omega) : f p ≤ 2 * m)).trans ?_
    rw [Finset.prod_const]
    refine Nat.pow_le_pow_right (by omega) ?_
    have hsub : S.filter (· ≤ Nat.sqrt (2 * m)) ⊆ Finset.Icc 1 (Nat.sqrt (2 * m)) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hx1).2.one_lt.le, hx2⟩
    exact (Finset.card_le_card hsub).trans_eq (by simp)
  · refine (Finset.prod_le_prod fun p hp => ?_).trans
      (Finset.prod_le_prod_of_subset_of_one_le (fun x hx => (Finset.mem_filter.mp hx).1)
        fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
    exact (Nat.pow_le_pow_right (Finset.mem_filter.mp h1).2.one_lt.le
      (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2)))).trans (pow_one p).le

private theorem size_sqrt_bound_step : ∀ k : ℕ, 14 ≤ k →
    k * 2 ^ (k / 2 + 1) + k + 5 ≤ 2 ^ (k - 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hk14 : k = 14
    · subst hk14; decide
    · by_cases hk15 : k = 15
      · subst hk15; decide
      · have hk2 : 14 ≤ k - 2 := by omega
        have hprev := ih (k - 2) (by omega) hk2
        have hdiv : k / 2 + 1 = ((k - 2) / 2 + 1) + 1 := by omega
        have hpow_sub : 2 ^ (k - 2) = 4 * 2 ^ (k - 2 - 2) := by
          have : k - 2 = (k - 2 - 2) + 2 := by omega
          conv_lhs => rw [this, pow_add]
          ring
        rw [hdiv, pow_succ, hpow_sub]
        have h2 : 2 ^ ((k - 2) / 2 + 1) ≥ 1 := Nat.one_le_two_pow
        have hk_le : k ≤ 2 * (k - 2) := by omega
        have h1 : k * (2 ^ ((k - 2) / 2 + 1) * 2) ≤ 4 * ((k - 2) * 2 ^ ((k - 2) / 2 + 1)) := by
          have := Nat.mul_le_mul_right (2 ^ ((k - 2) / 2 + 1)) hk_le
          linarith
        nlinarith

private theorem eight_mul_factor_lt_two_pow {m : ℕ} (hm : 4096 ≤ m) :
    8 * m * (2 * m) ^ Nat.sqrt (2 * m) < 2 ^ m := by
  set k := Nat.size (2 * m)
  have hk_ge : 14 ≤ k := by
    have h1 : 2 ^ 13 ≤ 2 * m := by omega
    have h2 : 2 * m < 2 ^ k := Nat.lt_size_self (2 * m)
    by_contra hlt
    have : 2 ^ k ≤ 2 ^ 13 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hm_ge : 2 ^ (k - 2) ≤ m := by
    have hpow : 2 ^ (k - 1) ≤ 2 * m := by
      by_contra hlt
      push Not at hlt
      have : (2 * m).size ≤ k - 1 := Nat.size_le.mpr hlt
      omega
    have heq : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      have h1 : k - 1 = (k - 2) + 1 := by omega
      conv_lhs => rw [h1, pow_succ']
    omega
  have hsqrt : Nat.sqrt (2 * m) < 2 ^ (k / 2 + 1) := by
    refine Nat.sqrt_lt'.mpr ?_
    calc 2 * m < 2 ^ k := Nat.lt_size_self (2 * m)
      _ ≤ 2 ^ ((k / 2 + 1) * 2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ (k / 2 + 1)) ^ 2 := pow_mul 2 (k / 2 + 1) 2
  have h1 : (2 * m) ^ Nat.sqrt (2 * m) ≤ 2 ^ (k * 2 ^ (k / 2 + 1)) := by
    calc (2 * m) ^ Nat.sqrt (2 * m)
        ≤ (2 ^ k) ^ Nat.sqrt (2 * m) := Nat.pow_le_pow_left (Nat.lt_size_self (2 * m)).le _
      _ = 2 ^ (k * Nat.sqrt (2 * m)) := (pow_mul 2 k _).symm
      _ ≤ 2 ^ (k * 2 ^ (k / 2 + 1)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left k hsqrt.le)
  have h2 : 8 * m < 2 ^ (k + 3) := by
    have hlt : 2 * m < 2 ^ k := Nat.lt_size_self (2 * m)
    have hpow : 2 ^ (k + 3) = 4 * 2 * 2 ^ k := by rw [pow_add]; ring
    omega
  have h3 : k * 2 ^ (k / 2 + 1) + (k + 3) ≤ m := by
    have := size_sqrt_bound_step k hk_ge
    omega
  calc 8 * m * (2 * m) ^ Nat.sqrt (2 * m)
      < 2 ^ (k + 3) * 2 ^ (k * 2 ^ (k / 2 + 1)) :=
        Nat.mul_lt_mul_of_lt_of_le' h2 h1 (by positivity)
    _ = 2 ^ (k * 2 ^ (k / 2 + 1) + (k + 3)) := by rw [← pow_add, Nat.add_comm]
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) h3

/-- **Elementary Chebyshev prime-product lower bound:**
`4 * 2 ^ T < oddPrimorial (2 * T + 8192)` for every `T : ℕ`. -/
theorem four_mul_two_pow_lt_oddPrimorial (T : ℕ) :
    4 * 2 ^ T < oddPrimorial (2 * T + 8192) := by
  let m := T + 4096
  have hm_ge : 4096 ≤ m := by omega
  have h2m : 2 * m = 2 * T + 8192 := by omega
  rw [← h2m]
  have hcb : 4 ^ m < m * m.centralBinom := Nat.four_pow_lt_mul_centralBinom m (by omega)
  have hfac : m.centralBinom ≤ (2 * m) ^ Nat.sqrt (2 * m) * primorial (2 * m) :=
    centralBinom_le_pow_sqrt_mul_primorial m (by omega)
  have hprim : 2 * oddPrimorial (2 * m) = primorial (2 * m) :=
    two_mul_oddPrimorial_eq_primorial (by omega)
  have hsmall := eight_mul_factor_lt_two_pow hm_ge
  let F := 2 * m * (2 * m) ^ Nat.sqrt (2 * m)
  have h4F : 4 * F < 2 ^ m := by
    have : 4 * F = 8 * m * (2 * m) ^ Nat.sqrt (2 * m) := by dsimp only [F]; ring
    omega
  have h4m : 2 ^ m * 2 ^ m = 4 ^ m := by
    rw [← mul_pow]; rfl
  have hchain : (4 * 2 ^ T) * F < oddPrimorial (2 * m) * F := by
    calc (4 * 2 ^ T) * F
        = 2 ^ T * (4 * F) := by ring
      _ < 2 ^ T * 2 ^ m := Nat.mul_lt_mul_of_pos_left h4F (Nat.two_pow_pos T)
      _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 4 ^ m := h4m
      _ < m * m.centralBinom := hcb
      _ ≤ m * ((2 * m) ^ Nat.sqrt (2 * m) * primorial (2 * m)) := Nat.mul_le_mul_left m hfac
      _ = m * ((2 * m) ^ Nat.sqrt (2 * m) * (2 * oddPrimorial (2 * m))) := by rw [← hprim]
      _ = oddPrimorial (2 * m) * F := by dsimp only [F]; ring
  exact Nat.lt_of_mul_lt_mul_right hchain

/-- Eight-fold Chebyshev prime-product lower bound: `8 * 2 ^ T < oddPrimorial (2 * T + 8194)`. -/
theorem eight_mul_two_pow_lt_oddPrimorial (T : ℕ) :
    8 * 2 ^ T < oddPrimorial (2 * T + 8194) := by
  have h := four_mul_two_pow_lt_oddPrimorial (T + 1)
  have hpow : 4 * 2 ^ (T + 1) = 8 * 2 ^ T := by rw [pow_succ]; ring
  have harg : 2 * (T + 1) + 8192 = 2 * T + 8194 := by omega
  rwa [hpow, harg] at h

/-- Complementary modulus `M / p = ∏_{q ∈ P \ {p}} q`. -/
@[expose] def crtCofactor (P : Finset ℕ) (p : ℕ) : ℕ :=
  ∏ q ∈ P.erase p, q

/-- Modular inverse of `crtCofactor P p` modulo `p`, as a natural in `[0, p)`. -/
@[expose] def crtInv (P : Finset ℕ) (p : ℕ) : ℕ :=
  ((crtCofactor P p : ZMod p)⁻¹).val

/-- CRT scaled residue `(X * (M / p)⁻¹) mod p` in `[0, p)`. -/
@[expose] def crtResidue (P : Finset ℕ) (X : ℤ) (p : ℕ) : ℕ :=
  ((X : ZMod p) * (crtInv P p : ZMod p)).val

theorem crtCofactor_mul_eq {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) :
    crtCofactor P p * p = ∏ q ∈ P, q := by
  rw [crtCofactor, mul_comm]
  exact Finset.mul_prod_erase P (fun q => q) hp

theorem coprime_crtCofactor {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {p : ℕ} (hp : p ∈ P) :
    Nat.Coprime (crtCofactor P p) p := by
  refine Nat.Coprime.prod_left fun q hq => ?_
  obtain ⟨hne, hqP⟩ := Finset.mem_erase.mp hq
  exact (Nat.coprime_primes (hP q hqP) (hP p hp)).mpr hne

theorem crtInv_mul_crtCofactor_zmod {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {p : ℕ} (hp : p ∈ P) :
    (crtInv P p : ZMod p) * (crtCofactor P p : ZMod p) = 1 := by
  have : Fact p.Prime := ⟨hP p hp⟩
  have hcop : Nat.Coprime (crtCofactor P p) p := coprime_crtCofactor hP hp
  have hne : (crtCofactor P p : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ crtCofactor P p := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have : p = 1 := Nat.eq_one_of_dvd_one (hcop.symm ▸ Nat.dvd_gcd (dvd_refl p) hdvd)
    exact (hP p hp).ne_one this
  unfold crtInv
  rw [ZMod.natCast_zmod_val, inv_mul_cancel₀ hne]

/-- **Exact CRT circle identity:** for any finite set `P` of primes with product `M` and any
integer `X`, `∑_{p ∈ P} crtResidue P X p / p = X / M + K` for some integer `K`. -/
theorem crt_circle_identity {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (X : ℤ) :
    ∃ K : ℤ,
      ∑ p ∈ P, (crtResidue P X p : ℚ) / (p : ℚ) =
        (X : ℚ) / ((∏ p ∈ P, p : ℕ) : ℚ) + (K : ℚ) := by
  let M : ℕ := ∏ p ∈ P, p
  let S : ℤ := ∑ p ∈ P, (crtResidue P X p : ℤ) * (crtCofactor P p : ℤ)
  have hM_pos : 0 < M := Finset.prod_pos fun p hp => (hP p hp).pos
  have hdvd_each : ∀ q ∈ P, (q : ℤ) ∣ S - X := by
    intro q hq
    have : Fact q.Prime := ⟨hP q hq⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [S, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    have hsum : ∑ p ∈ P, (crtResidue P X p : ZMod q) * (crtCofactor P p : ZMod q) =
        (crtResidue P X q : ZMod q) * (crtCofactor P q : ZMod q) := by
      refine Finset.sum_eq_single q (fun p hp hne => ?_) (fun hnot => absurd hq hnot)
      have hq_dvd : q ∣ crtCofactor P p :=
        Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr ⟨hne.symm, hq⟩)
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd, mul_zero]
    rw [hsum]
    unfold crtResidue
    rw [ZMod.natCast_zmod_val, mul_assoc, crtInv_mul_crtCofactor_zmod hP hq, mul_one, sub_self]
  have hdvd_M : (M : ℤ) ∣ S - X := by
    have hpair : (P : Set ℕ).Pairwise fun a b => IsCoprime (a : ℤ) (b : ℤ) := by
      intro a ha b hb hne
      exact ((Nat.coprime_primes (hP a ha) (hP b hb)).mpr hne).isCoprime
    simpa only [M, Nat.cast_prod] using Finset.prod_dvd_of_coprime hpair hdvd_each
  obtain ⟨K, hK⟩ := hdvd_M
  refine ⟨K, ?_⟩
  have hM_ne : ((M : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  have hS_eq : (S : ℚ) = (X : ℚ) + (M : ℚ) * (K : ℚ) := by
    have : S = X + (M : ℤ) * K := by linarith
    exact_mod_cast this
  have hterm : ∀ p ∈ P, (crtResidue P X p : ℚ) / (p : ℚ) =
      ((crtResidue P X p : ℚ) * (crtCofactor P p : ℚ)) / (M : ℚ) := by
    intro p hp
    have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p hp).ne_zero
    have hMp : (crtCofactor P p : ℚ) * (p : ℚ) = (M : ℚ) := by
      exact_mod_cast crtCofactor_mul_eq hp
    field_simp [hp_ne, hM_ne]
    rw [← hMp]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hsum_cast : (∑ p ∈ P, (crtResidue P X p : ℚ) * (crtCofactor P p : ℚ)) = (S : ℚ) := by
    simp only [S, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [hsum_cast, hS_eq, add_div, mul_div_cancel_left₀ _ hM_ne]

/-- Primitive root predicate modulo prime `p`: `1 ≤ g < p` and `g ^ e % p ≠ 1` for all
`1 ≤ e < p - 1`. -/
@[expose] def isPrimRoot (p g : ℕ) : Prop :=
  1 ≤ g ∧ g < p ∧ ∀ e < p - 1, 1 ≤ e → g ^ e % p ≠ 1

instance (p g : ℕ) : Decidable (isPrimRoot p g) :=
  inferInstanceAs (Decidable (1 ≤ g ∧ g < p ∧ ∀ e < p - 1, 1 ≤ e → g ^ e % p ≠ 1))

/-- Every prime `p` admits a primitive root `g ∈ [1, p)`. -/
theorem exists_primRoot {p : ℕ} (hp : p.Prime) : ∃ g, isPrimRoot p g := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf u = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units]
  refine ⟨u.val.val, ?_, u.val.val_lt, fun e helt he1 heq => ?_⟩
  · have hne : (u.val : ZMod p) ≠ 0 := Units.ne_zero u
    by_contra h0
    have : u.val.val = 0 := by omega
    exact hne (by rw [← ZMod.natCast_zmod_val u.val, this, Nat.cast_zero])
  · have hu_pow : u ^ e = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      have hcast : ((u.val.val ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [ZMod.natCast_eq_natCast_iff', heq, Nat.one_mod_eq_one.mpr hp.ne_one]
      simpa only [Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one] using hcast
    have hdvd := orderOf_dvd_of_pow_eq_one hu_pow
    rw [hord] at hdvd
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

/-- Discrete-log representation: for any prime `p`, primitive root `g`, and `a` coprime to `p`,
there is a unique exponent `e < p - 1` with `g ^ e % p = a % p`. -/
theorem exists_unique_dlog {p g a : ℕ} (hp : p.Prime) (hg : isPrimRoot p g)
    (ha : ¬p ∣ a) : ∃! e, e < p - 1 ∧ g ^ e % p = a % p := by
  have : Fact p.Prime := ⟨hp⟩
  have hg1 : 1 ≤ g := hg.1
  have hgp : g < p := hg.2.1
  have hp2 : 2 ≤ p := hp.two_le
  have hg_ne : (g : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff g p).mp h0
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have ha_ne : (a : ZMod p) ≠ 0 := fun h0 => ha ((ZMod.natCast_eq_zero_iff a p).mp h0)
  let ug : (ZMod p)ˣ := Units.mk0 (g : ZMod p) hg_ne
  let ua : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha_ne
  have hord : orderOf ug = p - 1 := by
    have hdvd : orderOf ug ∣ p - 1 := by
      rw [← ZMod.card_units p, ← Nat.card_eq_fintype_card]
      exact orderOf_dvd_natCard ug
    have hpos : 0 < orderOf ug := orderOf_pos ug
    by_contra hne
    have hlt : orderOf ug < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
    have h1 : (ug ^ orderOf ug : (ZMod p)ˣ) = 1 := pow_orderOf_eq_one ug
    have hmod : g ^ orderOf ug % p = 1 := by
      have hv := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p).val) h1
      simp only [Units.val_pow_eq_pow_val, Units.val_one, ug, Units.val_mk0, ← Nat.cast_pow,
        ZMod.val_natCast, ZMod.val_one] at hv
      exact hv
    exact hg.2.2 (orderOf ug) hlt hpos hmod
  have hmem : ua ∈ Subgroup.zpowers ug := by
    have hcard : Nat.card (Subgroup.zpowers ug) = Nat.card (ZMod p)ˣ := by
      rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card, ZMod.card_units]
    have htop : Subgroup.zpowers ug = ⊤ := Subgroup.eq_top_of_card_eq _ hcard
    rw [htop]; trivial
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  let e := Int.toNat (k % (p - 1 : ℕ))
  have hp1_pos : (0 : ℤ) < (p - 1 : ℕ) := by omega
  have he_lt : e < p - 1 := by
    have hmod := Int.emod_lt_of_pos k hp1_pos
    have hnn := Int.emod_nonneg k hp1_pos.ne'
    dsimp only [e]; omega
  have he_pow : ug ^ e = ua := by
    have hke : (e : ℤ) = k % (p - 1 : ℕ) := Int.toNat_of_nonneg (Int.emod_nonneg k hp1_pos.ne')
    rw [← zpow_natCast, hke, ← hk, ← hord, zpow_mod_orderOf]
  refine ⟨e, ⟨he_lt, ?_⟩, fun e' ⟨he'_lt, he'_eq⟩ => ?_⟩
  · have hv := congrArg (fun x : (ZMod p)ˣ => (x : ZMod p).val) he_pow
    simp only [Units.val_pow_eq_pow_val, ug, ua, Units.val_mk0, ← Nat.cast_pow,
      ZMod.val_natCast] at hv
    exact hv
  · have hpow' : ug ^ e' = ua := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, ug, ua, Units.val_mk0, ← Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr he'_eq
    have heq : ug ^ e' = ug ^ e := hpow'.trans he_pow.symm
    have hcong : e' % (p - 1) = e % (p - 1) := by
      have hc := (pow_eq_pow_iff_modEq (x := ug)).mp heq
      rw [hord] at hc
      exact hc
    rw [Nat.mod_eq_of_lt he'_lt, Nat.mod_eq_of_lt he_lt] at hcong
    exact hcong

/-- **Primitive-root discrete-log product formula modulo prime `p`:**
`∏ q ∈ Q, (q : ZMod p) = (g : ZMod p) ^ (∑ q ∈ Q, e q)` whenever `g ^ (e q) % p = q % p`
for every `q ∈ Q`. -/
theorem primRoot_prod_eq_pow_sum {p g : ℕ} {Q : Finset ℕ} {e : ℕ → ℕ}
    (h : ∀ q ∈ Q, g ^ e q % p = q % p) :
    ∏ q ∈ Q, (q : ZMod p) = (g : ZMod p) ^ (∑ q ∈ Q, e q) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun q hq => ?_
  rw [← Nat.cast_pow]
  exact ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr (h q hq)).symm

/-- Fermat's Little Theorem formula for `crtInv`: for `p ∈ P`,
`crtInv P p = (crtCofactor P p % p) ^ (p - 2) % p`. -/
theorem crtInv_eq_pow_sub_two {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {p : ℕ} (hp : p ∈ P) :
    crtInv P p = (crtCofactor P p % p) ^ (p - 2) % p := by
  have : Fact p.Prime := ⟨hP p hp⟩
  have h2 : 2 ≤ p := (hP p hp).two_le
  have hne : (crtCofactor P p : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hcop := coprime_crtCofactor hP hp
    exact (hP p hp).ne_one (Nat.eq_one_of_dvd_one (hcop.symm ▸ Nat.dvd_gcd (dvd_refl p) hdvd))
  have hfermat : (crtCofactor P p : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one hne
  have hinv_eq : (crtCofactor P p : ZMod p)⁻¹ = (crtCofactor P p : ZMod p) ^ (p - 2) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
    exact hfermat
  unfold crtInv
  rw [hinv_eq, ← Nat.cast_pow, ZMod.val_natCast, Nat.pow_mod]

/-- Dyadic precision parameter `B(Y) = Nat.log2 (32 * Y) + 1`, guaranteeing `32 * Y < 2 ^ B(Y)`. -/
@[expose] def crtPrecBits (Y : ℕ) : ℕ := Nat.log2 (32 * Y) + 1

/-- Middle band `[3/32, 29/32)` in `B`-bit fixed-point arithmetic (`v < 2 ^ B`). -/
@[expose] def inMidBand (B v : ℕ) : Prop :=
  3 * 2 ^ (B - 5) ≤ v ∧ v < 29 * 2 ^ (B - 5)

/-- Positive band `[3/32, 10/32)` in `B`-bit fixed-point arithmetic (`v < 2 ^ B`). -/
@[expose] def inPosBand (B v : ℕ) : Prop :=
  3 * 2 ^ (B - 5) ≤ v ∧ v < 10 * 2 ^ (B - 5)

instance (B v : ℕ) : Decidable (inMidBand B v) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (B v : ℕ) : Decidable (inPosBand B v) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Truncated dyadic CRT sum at doubling step `k`:
`s_k = ∑_{p ∈ oddPrimesUpTo Y} ⌊2 ^ B * r_{p,k} / p⌋`. -/
@[expose] def crtDoublingSum (Y B : ℕ) (X : ℤ) (k : ℕ) : ℕ :=
  ∑ p ∈ oddPrimesUpTo Y, (2 ^ B * crtResidue (oddPrimesUpTo Y) ((2 : ℤ) ^ k * X) p) / p

private theorem oddPrimesUpTo_prime {Y p : ℕ} (hp : p ∈ oddPrimesUpTo Y) : p.Prime :=
  (Finset.mem_filter.mp hp).2

private theorem two_pow_eq_32_mul {B : ℕ} (hB : 6 ≤ B) : 2 ^ B = 32 * 2 ^ (B - 5) := by
  have h : B = (B - 5) + 5 := by omega
  conv_lhs => rw [h, pow_add]
  ring

private theorem two_pow_eq_two_mul_pred_Q {k : ℕ} (hk : 0 < k) :
    (2 : ℚ) ^ k = 2 * (2 : ℚ) ^ (k - 1) := by
  have h : k = (k - 1) + 1 := by omega
  conv_lhs => rw [h, pow_succ']

private theorem crtPrecBits_spec {Y : ℕ} (hY : 1 ≤ Y) :
    6 ≤ crtPrecBits Y ∧ 32 * Y < 2 ^ crtPrecBits Y := by
  have hgt : 32 * Y < 2 ^ crtPrecBits Y := by
    unfold crtPrecBits
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) (32 * Y)
  have hge6 : 6 ≤ crtPrecBits Y := by
    by_contra hlt
    have : 2 ^ crtPrecBits Y ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨hge6, hgt⟩

private theorem crtDoublingSum_approx {Y : ℕ} (hY : 1 ≤ Y) (X : ℤ) (k : ℕ) :
    let B := crtPrecBits Y
    let M := oddPrimorial Y
    ∃ K : ℤ,
      ((crtDoublingSum Y B X k : ℚ) ≤
        (2 : ℚ) ^ B * ((2 : ℚ) ^ k * (X : ℚ) / (M : ℚ) + (K : ℚ))) ∧
      ((2 : ℚ) ^ B * ((2 : ℚ) ^ k * (X : ℚ) / (M : ℚ) + (K : ℚ)) <
        (crtDoublingSum Y B X k : ℚ) + (2 : ℚ) ^ (B - 5)) := by
  intro B M
  obtain ⟨hB6, h32Y⟩ := crtPrecBits_spec hY
  obtain ⟨K, hK⟩ := crt_circle_identity (P := oddPrimesUpTo Y) (fun _ hp => oddPrimesUpTo_prime hp)
    ((2 : ℤ) ^ k * X)
  have hmul : (2 : ℚ) ^ B * ((2 : ℚ) ^ k * (X : ℚ) / (M : ℚ) + (K : ℚ)) =
      ∑ p ∈ oddPrimesUpTo Y,
        ((2 ^ B * crtResidue (oddPrimesUpTo Y) ((2 : ℤ) ^ k * X) p : ℕ) : ℚ) / (p : ℚ) := by
    have hK' : ∑ p ∈ oddPrimesUpTo Y,
        (crtResidue (oddPrimesUpTo Y) ((2 : ℤ) ^ k * X) p : ℚ) / (p : ℚ) =
        (2 : ℚ) ^ k * (X : ℚ) / (M : ℚ) + (K : ℚ) := by
      simpa only [M, oddPrimorial, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hK
    rw [← hK', Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast; ring
  refine ⟨K, ?_, ?_⟩
  · rw [hmul, crtDoublingSum, Nat.cast_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (oddPrimesUpTo_prime hp).pos
    rw [le_div_iff₀ hp_pos]
    exact_mod_cast Nat.div_mul_le_self _ p
  · rw [hmul, crtDoublingSum, Nat.cast_sum]
    have hcard_le : (oddPrimesUpTo Y).card ≤ Y := by
      calc (oddPrimesUpTo Y).card ≤ (Finset.Icc 3 Y).card := Finset.card_filter_le _ _
        _ ≤ Y := by rw [Nat.card_Icc]; omega
    have hcard_lt : ((oddPrimesUpTo Y).card : ℚ) < (2 : ℚ) ^ (B - 5) := by
      have h1 : 32 * (oddPrimesUpTo Y).card < 2 ^ B := by
        dsimp only [B]; omega
      have h2 : 2 ^ B = 32 * 2 ^ (B - 5) := two_pow_eq_32_mul hB6
      have h3 : (oddPrimesUpTo Y).card < 2 ^ (B - 5) := by omega
      exact_mod_cast h3
    have hsum_lt :
        ∑ p ∈ oddPrimesUpTo Y,
          ((2 ^ B * crtResidue (oddPrimesUpTo Y) ((2 : ℤ) ^ k * X) p : ℕ) : ℚ) / (p : ℚ) ≤
        ∑ p ∈ oddPrimesUpTo Y,
          (((2 ^ B * crtResidue (oddPrimesUpTo Y) ((2 : ℤ) ^ k * X) p) / p : ℕ) : ℚ) +
        ((oddPrimesUpTo Y).card : ℚ) := by
      rw [show ((oddPrimesUpTo Y).card : ℚ) = ∑ _p ∈ oddPrimesUpTo Y, (1 : ℚ) by simp,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (oddPrimesUpTo_prime hp).pos
      rw [div_le_iff₀ hp_pos]
      have hlt := Nat.lt_div_mul_add (a := 2 ^ B * crtResidue (oddPrimesUpTo Y) ((2 : ℤ) ^ k * X) p)
        (oddPrimesUpTo_prime hp).pos
      have hle : 2 ^ B * crtResidue (oddPrimesUpTo Y) ((2 : ℤ) ^ k * X) p ≤
          ((2 ^ B * crtResidue (oddPrimesUpTo Y) ((2 : ℤ) ^ k * X) p) / p + 1) * p := by
        rw [Nat.add_mul, one_mul]; omega
      exact_mod_cast hle
    linarith

private theorem oddPrimorial_le_two_pow_two_mul (Y : ℕ) : oddPrimorial Y ≤ 2 ^ (2 * Y) := by
  have h1 : oddPrimorial Y ≤ primorial Y := by
    unfold oddPrimorial oddPrimesUpTo primorial
    refine Finset.prod_le_prod_of_subset_of_one_le (fun p hp => ?_) fun p hp _ =>
      (Finset.mem_filter.mp hp).2.one_lt.le
    obtain ⟨hIcc, hpr⟩ := Finset.mem_filter.mp hp
    rw [Finset.mem_Icc] at hIcc
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
  calc oddPrimorial Y ≤ primorial Y := h1
    _ ≤ 4 ^ Y := primorial_le_four_pow Y
    _ = 2 ^ (2 * Y) := by rw [pow_mul]; rfl

private theorem mod_two_pow_band_of_approx {B s : ℕ} {α : ℚ} {K : ℤ}
    (hB : 6 ≤ B)
    (hlo : (s : ℚ) ≤ (2 : ℚ) ^ B * (α + (K : ℚ)))
    (hhi : (2 : ℚ) ^ B * (α + (K : ℚ)) < (s : ℚ) + (2 : ℚ) ^ (B - 5)) :
    ∃ m : ℤ,
      ((s % 2 ^ B : ℕ) : ℚ) ≤ 32 * (2 : ℚ) ^ (B - 5) * (α + (m : ℚ)) ∧
      32 * (2 : ℚ) ^ (B - 5) * (α + (m : ℚ)) < ((s % 2 ^ B : ℕ) : ℚ) + (2 : ℚ) ^ (B - 5) := by
  have h2B : (2 : ℚ) ^ B = 32 * (2 : ℚ) ^ (B - 5) := by
    exact_mod_cast two_pow_eq_32_mul hB
  let q : ℕ := s / 2 ^ B
  have hs_div : (s : ℚ) = ((s % 2 ^ B : ℕ) : ℚ) + (2 : ℚ) ^ B * (q : ℚ) := by
    have : s = s % 2 ^ B + 2 ^ B * q := by
      dsimp only [q]; have := Nat.div_add_mod s (2 ^ B); omega
    exact_mod_cast this
  refine ⟨K - (q : ℤ), ?_, ?_⟩
  · have hcast : ((K - (q : ℤ) : ℤ) : ℚ) = (K : ℚ) - (q : ℚ) := by push_cast; rfl
    rw [hcast, ← h2B]
    linarith
  · have hcast : ((K - (q : ℤ) : ℤ) : ℚ) = (K : ℚ) - (q : ℚ) := by push_cast; rfl
    rw [hcast, ← h2B]
    linarith

private theorem mod_two_pow_band_bounds {B s : ℕ} {α : ℚ} {K : ℤ}
    (hB : 6 ≤ B) (hlo : (s : ℚ) ≤ (2 : ℚ) ^ B * (α + (K : ℚ)))
    (hhi : (2 : ℚ) ^ B * (α + (K : ℚ)) < (s : ℚ) + (2 : ℚ) ^ (B - 5)) :
    ∃ m : ℤ,
      ((s % 2 ^ B : ℕ) : ℚ) ≤ 32 * (2 : ℚ) ^ (B - 5) * (α + (m : ℚ)) ∧
      32 * (2 : ℚ) ^ (B - 5) * (α + (m : ℚ)) < ((s % 2 ^ B : ℕ) : ℚ) + (2 : ℚ) ^ (B - 5) ∧
      (0 : ℚ) < (2 : ℚ) ^ (B - 5) ∧
      (0 : ℚ) ≤ ((s % 2 ^ B : ℕ) : ℚ) ∧
      ((s % 2 ^ B : ℕ) : ℚ) < 32 * (2 : ℚ) ^ (B - 5) := by
  obtain ⟨m, hm1, hm2⟩ := mod_two_pow_band_of_approx hB hlo hhi
  have hlt : s % 2 ^ B < 32 * 2 ^ (B - 5) :=
    (Nat.mod_lt s (Nat.two_pow_pos B)).trans_eq (two_pow_eq_32_mul hB)
  exact ⟨m, hm1, hm2, by positivity, Nat.cast_nonneg _, by exact_mod_cast hlt⟩

private theorem band_of_pos_small {B s : ℕ} {α : ℚ} {K : ℤ}
    (hB : 6 ≤ B) (hlo : (s : ℚ) ≤ (2 : ℚ) ^ B * (α + (K : ℚ)))
    (hhi : (2 : ℚ) ^ B * (α + (K : ℚ)) < (s : ℚ) + (2 : ℚ) ^ (B - 5))
    (hα0 : 0 < α) (hα1 : α < 1 / 8) :
    inMidBand B (s % 2 ^ B) → inPosBand B (s % 2 ^ B) := by
  obtain ⟨m, hm1, hm2, hU, _, hv_lt⟩ := mod_two_pow_band_bounds hB hlo hhi
  intro ⟨hmid1, hmid2⟩
  refine ⟨hmid1, ?_⟩
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> cast_nlinarith
  rw [hm0, Int.cast_zero, add_zero] at hm1
  have hv10 : ((s % 2 ^ B : ℕ) : ℚ) < 10 * (2 : ℚ) ^ (B - 5) := by nlinarith
  exact_mod_cast hv10

private theorem band_of_pos_hit {B s : ℕ} {α : ℚ} {K : ℤ}
    (hB : 6 ≤ B) (hlo : (s : ℚ) ≤ (2 : ℚ) ^ B * (α + (K : ℚ)))
    (hhi : (2 : ℚ) ^ B * (α + (K : ℚ)) < (s : ℚ) + (2 : ℚ) ^ (B - 5))
    (hα0 : 1 / 8 ≤ α) (hα1 : α < 1 / 4) :
    inPosBand B (s % 2 ^ B) := by
  obtain ⟨m, hm1, hm2, hU, hv_nn, hv_lt⟩ := mod_two_pow_band_bounds hB hlo hhi
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> cast_nlinarith
  rw [hm0, Int.cast_zero, add_zero] at hm1 hm2
  have h1 : 3 * (2 : ℚ) ^ (B - 5) ≤ ((s % 2 ^ B : ℕ) : ℚ) := by nlinarith
  have h2 : ((s % 2 ^ B : ℕ) : ℚ) < 10 * (2 : ℚ) ^ (B - 5) := by nlinarith
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem band_of_neg_small {B s : ℕ} {α : ℚ} {K : ℤ}
    (hB : 6 ≤ B) (hlo : (s : ℚ) ≤ (2 : ℚ) ^ B * (α + (K : ℚ)))
    (hhi : (2 : ℚ) ^ B * (α + (K : ℚ)) < (s : ℚ) + (2 : ℚ) ^ (B - 5))
    (hα0 : -1 / 8 < α) (hα1 : α < 0) :
    ¬inPosBand B (s % 2 ^ B) := by
  obtain ⟨m, hm1, hm2, hU, hv_nn, hv_lt⟩ := mod_two_pow_band_bounds hB hlo hhi
  intro ⟨_, hpos2⟩
  have hm1' : m = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> cast_nlinarith
  rw [hm1', Int.cast_one] at hm2
  cast_nlinarith

private theorem band_of_neg_hit {B s : ℕ} {α : ℚ} {K : ℤ}
    (hB : 6 ≤ B) (hlo : (s : ℚ) ≤ (2 : ℚ) ^ B * (α + (K : ℚ)))
    (hhi : (2 : ℚ) ^ B * (α + (K : ℚ)) < (s : ℚ) + (2 : ℚ) ^ (B - 5))
    (hα0 : -1 / 4 < α) (hα1 : α ≤ -1 / 8) :
    inMidBand B (s % 2 ^ B) ∧ ¬inPosBand B (s % 2 ^ B) := by
  obtain ⟨m, hm1, hm2, hU, hv_nn, hv_lt⟩ := mod_two_pow_band_bounds hB hlo hhi
  have hm1' : m = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> cast_nlinarith
  rw [hm1', Int.cast_one] at hm1 hm2
  have h3 : 3 * (2 : ℚ) ^ (B - 5) ≤ ((s % 2 ^ B : ℕ) : ℚ) := by nlinarith
  have h29 : ((s % 2 ^ B : ℕ) : ℚ) < 29 * (2 : ℚ) ^ (B - 5) := by nlinarith
  exact ⟨⟨by exact_mod_cast h3, by exact_mod_cast h29⟩, fun ⟨_, hpos2⟩ => by cast_nlinarith⟩

private theorem exists_dyadic_scale {Y n : ℕ} (hn : 0 < n) (h8 : 8 * n < oddPrimorial Y) :
    ∃ kStar, kStar ≤ 2 * Y ∧
      1 / 8 ≤ (2 : ℚ) ^ kStar * (n : ℚ) / (oddPrimorial Y : ℚ) ∧
      (2 : ℚ) ^ kStar * (n : ℚ) / (oddPrimorial Y : ℚ) < 1 / 4 ∧
      ∀ j < kStar, (2 : ℚ) ^ j * (n : ℚ) / (oddPrimorial Y : ℚ) < 1 / 8 := by
  classical
  set M := oddPrimorial Y
  have hM_Q : (0 : ℚ) < (M : ℚ) := by exact_mod_cast oddPrimorial_pos Y
  have htop : M ≤ 8 * 2 ^ (2 * Y) * n :=
    (oddPrimorial_le_two_pow_two_mul Y).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < 8)).trans (Nat.le_mul_of_pos_right _ hn))
  have hex : ∃ m : ℕ, M ≤ 8 * 2 ^ m * n := ⟨2 * Y, htop⟩
  let kStar := Nat.find hex
  have hk_spec : M ≤ 8 * 2 ^ kStar * n := Nat.find_spec hex
  have hk_pos : 0 < kStar := by
    by_contra h0
    have hk0 : kStar = 0 := by omega
    rw [hk0, pow_zero, mul_one] at hk_spec
    omega
  have hk_prev : 8 * 2 ^ (kStar - 1) * n < M :=
    lt_of_not_ge (Nat.find_min hex (by omega))
  refine ⟨kStar, Nat.find_min' hex htop, ?_, ?_, fun j hj => ?_⟩
  · rw [le_div_iff₀ hM_Q]
    cast_linarith [hk_spec]
  · rw [div_lt_iff₀ hM_Q, two_pow_eq_two_mul_pred_Q hk_pos]
    cast_linarith [hk_prev]
  · have hj_lt : 8 * 2 ^ j * n < M := lt_of_not_ge (Nat.find_min hex hj)
    rw [div_lt_iff₀ hM_Q]
    cast_linarith [hj_lt]

/-- **Exact CRT doubling dyadic sign-recovery theorem:**
for any `Y ≥ 1` and integer `X` with `8 * |X| < oddPrimorial Y`, letting `B = crtPrecBits Y`
and `s_k = crtDoublingSum Y B X k`, `0 < X` holds iff there exists `k ≤ 2 * Y` whose dyadic
residue `s_k % 2 ^ B` is the first to enter `inMidBand B` and lies in `inPosBand B`. -/
theorem crt_doubling_sign_recovery_iff {Y : ℕ} (hY : 1 ≤ Y) {X : ℤ}
    (hX : 8 * |X| < (oddPrimorial Y : ℤ)) :
    let B := crtPrecBits Y
    0 < X ↔
      ∃ k ≤ 2 * Y,
        (∀ j < k, ¬inMidBand B (crtDoublingSum Y B X j % 2 ^ B)) ∧
        inPosBand B (crtDoublingSum Y B X k % 2 ^ B) := by
  classical
  intro B
  obtain ⟨hB6, _⟩ := crtPrecBits_spec hY
  have hM_Q : (0 : ℚ) < (oddPrimorial Y : ℚ) := by exact_mod_cast oddPrimorial_pos Y
  rcases lt_trichotomy X 0 with hneg | rfl | hpos
  · refine iff_of_false (not_lt.mpr hneg.le) ?_
    rintro ⟨k, _, hfirst, hposk⟩
    have hcast : (((-X).toNat : ℕ) : ℚ) = -(X : ℚ) := by
      have : ((-X).toNat : ℤ) = -X := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    obtain ⟨kStar, _, hlo, hhi, hlt_all⟩ := exists_dyadic_scale (Y := Y) (n := (-X).toNat)
      (by omega) (by rw [abs_of_neg hneg] at hX; omega)
    have hq_neg (j : ℕ) :
        (2 : ℚ) ^ j * (X : ℚ) / (oddPrimorial Y : ℚ) =
          -((2 : ℚ) ^ j * (((-X).toNat : ℕ) : ℚ) / (oddPrimorial Y : ℚ)) := by
      rw [hcast]
      ring
    obtain ⟨Kh, hlo_h, hhi_h⟩ := crtDoublingSum_approx hY X kStar
    have hhit := band_of_neg_hit hB6 hlo_h hhi_h (by rw [hq_neg]; linarith)
      (by rw [hq_neg]; linarith)
    rcases lt_trichotomy k kStar with hlt | rfl | hgt
    · obtain ⟨Kj, hlo_j, hhi_j⟩ := crtDoublingSum_approx hY X k
      have hk_lt := hlt_all k hlt
      exact band_of_neg_small hB6 hlo_j hhi_j (by rw [hq_neg]; linarith)
        (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by exact_mod_cast hneg))
          hM_Q) hposk
    · exact hhit.2 hposk
    · exact hfirst kStar hgt hhit.1
  · refine iff_of_false (lt_irrefl 0) ?_
    rintro ⟨k, _, _, hposk⟩
    have hsum0 : crtDoublingSum Y B 0 k = 0 := by
      unfold crtDoublingSum crtResidue
      exact Finset.sum_eq_zero fun p _ => by simp
    rw [hsum0, Nat.zero_mod] at hposk
    have := Nat.two_pow_pos (B - 5)
    unfold inPosBand at hposk
    omega
  · refine iff_of_true hpos ?_
    have hcast : ((X.toNat : ℕ) : ℚ) = (X : ℚ) := by
      have : (X.toNat : ℤ) = X := Int.toNat_of_nonneg hpos.le
      exact_mod_cast this
    obtain ⟨kStar, hkStar_le, hlo, hhi, hlt_all⟩ := exists_dyadic_scale (Y := Y) (n := X.toNat)
      (by omega) (by rw [abs_of_pos hpos] at hX; omega)
    rw [hcast] at hlo hhi hlt_all
    obtain ⟨Kh, hlo_h, hhi_h⟩ := crtDoublingSum_approx hY X kStar
    have hpos_kStar := band_of_pos_hit hB6 hlo_h hhi_h hlo hhi
    have hmid_kStar : inMidBand B (crtDoublingSum Y B X kStar % 2 ^ B) :=
      ⟨hpos_kStar.1, hpos_kStar.2.trans (by
        have := Nat.two_pow_pos (B - 5)
        dsimp only [B] at this ⊢
        omega)⟩
    have hex_mid : ∃ m : ℕ, inMidBand B (crtDoublingSum Y B X m % 2 ^ B) := ⟨kStar, hmid_kStar⟩
    let k0 := Nat.find hex_mid
    have hk0_le : k0 ≤ kStar := Nat.find_min' hex_mid hmid_kStar
    refine ⟨k0, hk0_le.trans hkStar_le, fun j hj => Nat.find_min hex_mid hj, ?_⟩
    rcases eq_or_lt_of_le hk0_le with heq | hlt
    · rwa [heq]
    · obtain ⟨Kj, hlo_j, hhi_j⟩ := crtDoublingSum_approx hY X k0
      exact band_of_pos_small hB6 hlo_j hhi_j
        (div_pos (mul_pos (by positivity) (by exact_mod_cast hpos)) hM_Q)
        (hlt_all k0 hlt) (Nat.find_spec hex_mid)

/-- At most one `k` satisfies the first-mid-band condition. -/
theorem crt_doubling_first_unique {B : ℕ} {f : ℕ → ℕ} {k₁ k₂ : ℕ}
    (h₁ : (∀ j < k₁, ¬inMidBand B (f j)) ∧ inPosBand B (f k₁))
    (h₂ : (∀ j < k₂, ¬inMidBand B (f j)) ∧ inPosBand B (f k₂)) : k₁ = k₂ := by
  have hmid (v : ℕ) (hv : inPosBand B v) : inMidBand B v :=
    ⟨hv.1, hv.2.trans (by have := Nat.two_pow_pos (B - 5); omega)⟩
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · exact absurd (hmid _ h₁.2) (h₂.1 k₁ hlt)
  · exact heq
  · exact absurd (hmid _ h₂.2) (h₁.1 k₂ hgt)

end Cslib.Complexity
