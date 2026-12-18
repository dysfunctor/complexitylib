/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.ClockedDist
public import CslibFrontier.Computability.WordRAM.AddressSpace.Lift
public import CslibFrontier.Computability.WordRAM.Randomized.ExpectedCalls
public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.Dist
import CslibFrontier.Computability.WordRAM.AddressSpace.LiftRand
import CslibFrontier.Foundations.Analysis.ENNRealTsum
import CslibFrontier.Probability.PMF.Union

/-!
# Flat-program expected-time lifting for fixed-memory `Code`

Connects fixed-memory `compileCodeRand_execCodeDistBounded` to flat-program execution on
`p := (compileCodeRand isExact C a c).program out` and its single-port lifted program
`(AddressSpace.Code.ofCode (σ := AddressSpace.singleResizableSig) () rfl
  (compileCodeRand isExact C a c)).program`. Establishes fault-freedom, almost-sure halting,
expected time and `expectedRandCalls` bounds, upper-memory preservation for all addresses
`≥ base + packedWords S w₁ w₂` on every reachable halted state of `p`, exact zero-bias halting
probabilities on every `bidirHaltedFiber`, and `AddressSpace.PeakFrontierLe` at constant frontier
`base + packedWords S w₁ w₂` (certifying non-faulting execution via `PeakFrontierLe.faultFree` and
strict `< base + packedWords S w₁ w₂` loads and stores under `AddressSpace.Op.eval`) on the lifted
single-port program.

## Main results

* `Cslib.WordRAM.WordSize.compileCodeRand_program`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open scoped ENNReal

/-- Flat-program expected-time, `expectedRandCalls` (bounded by `T_tgt` via
`expectedRandCalls_le_expectedTime`), fault-freedom, almost-sure halting, constant-frontier
`AddressSpace.PeakFrontierLe` (implying `AddressSpace.RandFaultFree` via
`PeakFrontierLe.faultFree` and strict `< base + packedWords S w₁ w₂` loads and stores under
`AddressSpace.Op.eval` on the lifted single-port program), upper-memory preservation at addresses
`≥ base + packedWords S w₁ w₂` on halted states of `p`, and exact zero-bias halting-distribution
theorem for full `ExecCodeDistBounded` derivations (including `Code.loopUntil` and unbounded
`loop_geometric` retry loops), valid for every `a : ℕ`. -/
theorem compileCodeRand_program {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {μ_src : PMF (Data r)} {T_src : ℝ≥0∞} (out : Fin (randBidirRegs r C a)) (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecCodeDistBounded w₁ S c src μ_src T_src) :
    let L := base + packedWords S w₁ w₂
    let p := (compileCodeRand isExact C a c).program out
    let T_tgt : ℝ≥0∞ := (if w₁ ≤ w₂ then
        singleStepFactor * T_src + randBidirOverhead r C a
      else randMultiStepFactor C a (maxConstBits c) * T_src + 2)
      + 1
    RandFaultFree w₂ p ⟨0, tgt⟩ ∧
    AlmostSurelyHalts w₂ p ⟨0, tgt⟩ ∧
    AddressSpace.PeakFrontierLe w₂
      (AddressSpace.Code.ofCode (σ := AddressSpace.singleResizableSig) () rfl
        (compileCodeRand isExact C a c)).program
      ⟨0, ⟨tgt.regs, fun _ => ⟨w₂, L, tgt.mem⟩⟩⟩ (fun _ => L) ∧
    (∀ t v d, RandCfg.halted v d ∈ (evalRand w₂ p t ⟨0, tgt⟩).support →
      ∀ addr, L ≤ addr → d.mem addr = tgt.mem addr) ∧
    expectedTime w₂ p ⟨0, tgt⟩ ≤ T_tgt ∧
    expectedRandCalls w₂ p ⟨0, tgt⟩ ≤ T_tgt ∧
    ∀ y : Data r,
      (⨆ t : ℕ, (evalRand w₂ p t ⟨0, tgt⟩).toOuterMeasure
        (bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y)) =
        μ_src y := by
  classical
  intro L p _
  let emb (z) : RandCfg (randBidirRegs r C a) := .halted (z.regs out) z
  obtain ⟨μ, hcd, hsup, hmap⟩ := compileCodeRand_execCodeDistBounded hw₂ hC hfit htb hrel h
  obtain ⟨hexp, hff, -, hhalted⟩ := hcd.toExecCodeDist.program_halts out
  let sAS : AddressSpace.Data Unit (randBidirRegs r C a) := ⟨tgt.regs, fun _ => ⟨w₂, L, tgt.mem⟩⟩
  have hprog := (AddressSpace.CodeExecDist.of_execCodeDistBounded (x := sAS)
    (σ := AddressSpace.singleResizableSig) (t := ()) rfl (peakBound := fun _ => L)
    (fun _ => le_rfl) (fun _ => le_rfl) le_rfl (fun _ => htb.1) (fun a _ => htb.2 a)
    hcd).toExecProgramDist
  have hμ' (v d) : (μ.map fun z => (z.regs out, z)) (v, d) = if v = d.regs out then μ d else 0 := by
    rw [PMF.map_apply, tsum_eq_single d fun _ hu => by simp [hu.symm]]
    simp [Prod.mk.injEq]
  obtain ⟨hash, hpt⟩ := Probability.PMF.iSup_disjoint_fiber_eq (μ.map fun z => (z.regs out, z))
    (fun t => evalRand w₂ p t ⟨0, tgt⟩) (fun vd => {RandCfg.halted vd.1 vd.2}) (RandCfg.haltedSet _)
    (fun vd => evalRand_toOuterMeasure_mono w₂ p _ fun _ hm => hm ▸ ⟨vd.1, vd.2, rfl⟩)
    (fun vd => Set.singleton_subset_iff.mpr ⟨vd.1, vd.2, rfl⟩)
    (fun _ _ hne => Set.disjoint_singleton.mpr fun hm =>
      hne (Prod.ext (RandCfg.halted.inj hm).1 (RandCfg.halted.inj hm).2))
    fun ⟨v, d⟩ => hμ' v d ▸ by
      split_ifs with he
      · simpa only [he, PMF.toOuterMeasure_apply_singleton] using hhalted d
      · exact zero_le
  simp only [PMF.toOuterMeasure_apply_singleton, hμ'] at hpt
  have hmem_h {t v d} (hm : RandCfg.halted v d ∈ (evalRand w₂ p t ⟨0, tgt⟩).support) :
      v = d.regs out ∧ d ∈ μ.support := by
    have hp := (pos_iff_ne_zero.mpr ((PMF.mem_support_iff _ _).mp hm)).trans_le
      ((le_iSup (fun k => evalRand w₂ p k ⟨0, tgt⟩ (.halted v d)) t).trans_eq (hpt (v, d)))
    split_ifs at hp with hv
    · exact ⟨hv, (PMF.mem_support_iff _ _).mpr hp.ne'⟩
    · exact absurd hp (lt_irrefl 0)
  refine ⟨hff, ⟨hff, hash⟩, hprog.peakLe, fun _ _ _ hm => (hsup _ (hmem_h hm).2).2.2.1, hexp,
    (expectedRandCalls_le_expectedTime w₂ p ⟨0, tgt⟩).trans hexp, fun y => ?_⟩
  set dec := fun z : Data (randBidirRegs r C a) =>
    decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ src.mem (z.comap (Fin.castAdd r))
  set fib := bidirHaltedFiber r C a base S w₁ w₂ src.mem tgt.mem y
  simp_rw [← hmap, PMF.map_apply, PMF.toOuterMeasure_apply]
  rw [← ENNReal.tsum_iSup_of_monotone fun cfg _ _ hab => by
    cases cfg with
    | halted v d => exact Set.indicator_le_indicator (evalRand_halted_mono w₂ p ⟨0, tgt⟩ v d hab)
    | running _ | faulted => exact Set.indicator_apply_le fun h => by rcases h with ⟨_, _, ⟨⟩, _⟩,
    ← Function.Injective.tsum_eq (g := emb) (fun _ _ he => (RandCfg.halted.inj he).2)]
  · refine tsum_congr fun z => ?_
    by_cases hz : z ∈ μ.support
    · have hin : emb z ∈ fib ↔ y = dec z :=
        ⟨fun ⟨_, _, he, hr, ht, _⟩ => (RandCfg.halted.inj he).2 ▸ (decodeMulti_eq hr ht).symm,
         fun hy => ⟨z.regs out, z, rfl, hy ▸ (hsup z hz).2.2.2,
           hy ▸ fun _ ha => by simp [dec, decodeMultiData, Nat.not_lt.mpr ha], (hsup z hz).2.1⟩⟩
      by_cases hy : y = dec z
      · simpa only [Set.indicator_of_mem (hin.mpr hy), hy, ↓reduceIte] using hpt (z.regs out, z)
      · simp [hin, hy]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hz, ite_self, ENNReal.iSup_eq_zero]
      exact fun _ => Set.indicator_apply_eq_zero.mpr fun _ =>
        (PMF.apply_eq_zero_iff _ _).mpr fun hm => hz (hmem_h hm).2
  · exact fun cfg hsupp => not_not.mp fun hcfg => hsupp <| ENNReal.iSup_eq_zero.mpr fun _ =>
      Set.indicator_apply_eq_zero.mpr fun hc => match cfg, hc with
        | _, ⟨_, d, rfl, _⟩ => (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
          hcfg ⟨d, by simpa [emb] using (hmem_h hm).1.symm⟩

end Cslib.WordRAM.WordSize
