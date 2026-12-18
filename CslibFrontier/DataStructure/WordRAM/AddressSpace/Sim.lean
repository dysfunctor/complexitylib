/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.StepSim
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequence
import CslibFrontier.Computability.WordRAM.AddressSpace.StepSimRand
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Pullback
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.SuppCases

/-!
# Generic simulation lifting for three-address-space data structures

This module packages a whole-call `(c, q)` simulation between two three-address-space `DSCode`
bundles as `DSSim` and provides three universe-polymorphic certificate lifters: `DSSim.liftDet` for
deterministic `StateTransitionImpl`, `DSSim.liftRand` for seed-coupled
`Randomized.StateTransitionImpl`, and `DSSim.liftObliv` for `Randomized.ObliviousSequenceImpl`.

A single `DSSim` supplies an existential `WrappedSim` witness for `P₁.initProg` and one for each
admissible call to `P₁.opProg`, with separate initialization and operation step-count and
retry-probability bounds (`cInit`, `ovInit`, `qInit` and `cOp`, `ovOp`, `qOp`), a separate
initialization peak `initPk₂` and input bank `initIn₂`, and a deterministic state decoder
`decodeState` paired with a persistent-state invariant `stateInv`. Because `init_sim` and `op_sim`
are `Prop`-valued, `DSSim` lives in `Type` and `DSSim.liftDet` stays computable while ignoring
`qInit` and `qOp`. The randomized lifters glue latent source distributions to target halting store
distributions via `Cslib.Probability.PMF.pmfPullback`, recovering the read-only `.input` port from
the source call store by `Op.eval_readOnly_eq`. All three lifters are exposed so their resource,
encoding, and representation fields reduce directly for external callers, and they carry the full
soundness and cost proofs inside the returned certificates.

This module is original library infrastructure; it does not formalize a cited theorem.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.DSSim`: whole-call `(c, q)` simulation certificate
  between two `DSCode` bundles.
* `Cslib.DataStructure.WordRAM.AddressSpace.DSSim.liftDet`: computable lifter for deterministic
  `StateTransitionImpl` certificates.
* `Cslib.DataStructure.WordRAM.AddressSpace.DSSim.liftRand`: lifter for seed-coupled
  `Randomized.StateTransitionImpl` certificates, preserving `Seed`, `seedLaw`, `seedSlack`, and
  `singleState`.
* `Cslib.DataStructure.WordRAM.AddressSpace.DSSim.liftObliv`: lifter for
  `Randomized.ObliviousSequenceImpl` certificates, preserving `Latent` and `S.Contract`.
-/

public section

open scoped ENNReal

namespace Cslib.DataStructure.WordRAM.AddressSpace

open Cslib (ProbComp)
open Cslib.WordRAM (Basis Fits fits_zero ResizeMode AddressSpaceSig AddressSpaceStore)
open Cslib.WordRAM.AddressSpace
open Cslib.DataStructure (StateTransitionSpec ObliviousSequenceSpec)
open Cslib.DataStructure.SeedCoupled
  (CoupledState LatentState StepOutcome SeqOutcome PrefixExecSteps SeedConstraint
    SingleStateSupport forall_support_map_ofLatentState)
open Cslib.DataStructure.WordRAM.AddressSpace.Randomized
  (CodeExecStore ObliviousPeakFits latentStatePort)
open Cslib.Probability.PMF
  (RepInv map_congr_on_support pmfPullback pmfPullback_map_fst pmfPullback_map_snd
    pmfPullback_support tsum_map_mul tsum_mul_affine tsum_mul_congr_support)

universe u v z

private abbrev Store := AddressSpaceStore ThreeAddressSpacePort

/-! ## `DSSim` certificate -/

/-- Whole-call `(c, q)` simulation certificate from `P₁` (at CPU width `w₁`, `.state` width `sw₁`,
`.output` width `outW₁`) to `P₂` (at CPU width `w₂`, `.state` width `sw₂`, `.output` width
`outW₂`), anchored at source initialization parameters `(initFr₁, initPk₁, initOutLen₁, initIn₁)`.

The `init_sim` and `op_sim` fields are existential propositions over `WrappedSim`, keeping `DSSim`
in `Type` and `DSSim.liftDet` computable. Additive overheads satisfy
`W.cPre + W.sim.cHalt ≤ ov + 1` so the trailing `Instr.halt` is accounted for without `ℕ`
subtraction. Strict bounds `qInit < 1` and `qOp < 1` ensure `1 - qInit` and `1 - qOp` are nonzero
in the expected-time dilation factors `(c : ℝ≥0∞) / (1 - q)`. -/
structure DSSim {rm₁ rm₂ : ResizeMode} {B₁ B₂ : Basis} {r₁ r₂ : ℕ}
    (w₁ w₂ sw₁ sw₂ outW₁ outW₂ : ℕ)
    (P₁ : DSCode rm₁ B₁ r₁) (P₂ : DSCode rm₂ B₂ r₂)
    (initFr₁ initPk₁ initOutLen₁ : ℕ) (initIn₁ : WordRAM.AddressSpace) where
  /-- Map from source `.state` frontier bounds to target `.state` frontier bounds. -/
  spaceMap : ℕ → ℕ
  /-- `spaceMap` is monotone. -/
  spaceMap_mono : Monotone spaceMap
  /-- Initial zero-filled target `.state` frontier supplied to `P₂.initProg`. -/
  initFr₂ : ℕ
  /-- Peak target `.state` frontier bound during `P₂.initProg`, kept separate from
  `spaceMap initPk₁` to allow transient initialization scratch. -/
  initPk₂ : ℕ
  /-- Read-only target `.input` bank supplied to `P₂.initProg`, kept separate from `mapOpIn` to
  allow extra initialization parameters. -/
  initIn₂ : WordRAM.AddressSpace
  /-- Boundedness of `initIn₂` from boundedness of `initIn₁`. -/
  initIn₂_bounded : initIn₁.Bounded → initIn₂.Bounded
  /-- Map from a source operation's `.input` bank and `.output` length to the target `.input`
  bank. -/
  mapOpIn : WordRAM.AddressSpace → ℕ → WordRAM.AddressSpace
  /-- `mapOpIn` preserves boundedness for every source `.output` length. -/
  mapOpIn_bounded : ∀ {inp L}, inp.Bounded → (mapOpIn inp L).Bounded
  /-- Map from a source `.output` frontier to the target `.output` frontier. -/
  outLenMap : ℕ → ℕ
  /-- Decoder recovering a source `.output` bank of length `outL₁` from a target `.output` bank. -/
  decodeOut : ℕ → WordRAM.AddressSpace → WordRAM.AddressSpace
  /-- Representation invariant on the persistent target `.state` bank. -/
  stateInv : WordRAM.AddressSpace → Prop
  /-- Decoder recovering the logical source `.state` bank from a target `.state` bank. -/
  decodeState : WordRAM.AddressSpace → WordRAM.AddressSpace
  /-- Target `.state` banks meeting `stateInv` with a bounded width-`sw₁` decoded bank are bounded
  and have cell width `sw₂`. -/
  state_bounded : ∀ {st₂}, stateInv st₂ → (decodeState st₂).Bounded →
    (decodeState st₂).width = sw₁ → st₂.Bounded ∧ st₂.width = sw₂
  /-- Target `.state` banks meeting `stateInv` obey `spaceMap` on the decoded frontier. -/
  state_frontier_le : ∀ {st₂}, stateInv st₂ → st₂.frontier ≤ spaceMap (decodeState st₂).frontier
  /-- Per-step and per-retry-round target step-count bound for `P₂.initProg`. -/
  cInit : ℕ
  /-- Additive target step-count overhead for `P₂.initProg`, excluding the trailing `Instr.halt`. -/
  ovInit : ℕ
  /-- Per-round retry-probability upper bound for `P₂.initProg`. -/
  qInit : ℝ≥0∞
  /-- Strict sub-unit retry bound for `P₂.initProg`. -/
  qInit_lt_one : qInit < 1
  /-- Per-step and per-retry-round target step-count bound for `P₂.opProg`. -/
  cOp : ℕ
  /-- Additive target step-count overhead for `P₂.opProg`, excluding the trailing `Instr.halt`. -/
  ovOp : ℕ
  /-- Per-round retry-probability upper bound for `P₂.opProg`. -/
  qOp : ℝ≥0∞
  /-- Strict sub-unit retry bound for `P₂.opProg`. -/
  qOp_lt_one : qOp < 1
  /-- Per-call admissibility predicate on `(st₁, inp₁, outL₁, pk₁)` for operation simulation. -/
  opCallOk : WordRAM.AddressSpace → WordRAM.AddressSpace → ℕ → ℕ → Prop
  /-- Whole-call simulation of `P₁.initProg` by `P₂.initProg` from initial call stores. -/
  init_sim : initIn₁.Bounded → initFr₁ ≤ initPk₁ → Fits w₂ initPk₂ → Fits w₁ initPk₁ →
    ∃ W : WrappedSim w₁ w₂ P₁.initProg P₂.initProg
      (.init (callStore (zeroAddressSpace sw₁ initFr₁) initIn₁ outW₁ initOutLen₁))
      (.init (callStore (zeroAddressSpace sw₂ initFr₂) initIn₂ outW₂ (outLenMap initOutLen₁))),
      W.sim.c ≤ cInit ∧ W.cPre + W.sim.cHalt ≤ ovInit + 1 ∧ W.sim.q ≤ qInit ∧
      W.sim.peakOk (threeAddressSpacePeak initPk₁ initIn₁.frontier initOutLen₁) ∧
      (W.pkPre ⊔ W.sim.peakMap (threeAddressSpacePeak initPk₁ initIn₁.frontier initOutLen₁)) ≤
        threeAddressSpacePeak initPk₂ initIn₂.frontier (outLenMap initOutLen₁) ∧
      ∀ fin₁ fin₂, W.sim.ExitRel fin₁ fin₂ →
        stateInv (fin₂ .state) ∧ decodeState (fin₂ .state) = fin₁ .state ∧
        decodeOut initOutLen₁ (fin₂ .output) = fin₁ .output
  /-- Whole-call simulation of `P₁.opProg` by `P₂.opProg` from any admissible represented state. -/
  op_sim : ∀ {st₂ inp₁ outL₁ pk₁}, stateInv st₂ →
    (decodeState st₂).Bounded → (decodeState st₂).width = sw₁ →
    (decodeState st₂).frontier ≤ pk₁ → inp₁.Bounded →
    opCallOk (decodeState st₂) inp₁ outL₁ pk₁ → Fits w₂ (spaceMap pk₁) → Fits w₁ pk₁ →
    ∃ W : WrappedSim w₁ w₂ P₁.opProg P₂.opProg
      (.init (callStore (decodeState st₂) inp₁ outW₁ outL₁))
      (.init (callStore st₂ (mapOpIn inp₁ outL₁) outW₂ (outLenMap outL₁))),
      W.sim.c ≤ cOp ∧ W.cPre + W.sim.cHalt ≤ ovOp + 1 ∧ W.sim.q ≤ qOp ∧
      W.sim.peakOk (threeAddressSpacePeak pk₁ inp₁.frontier outL₁) ∧
      (W.pkPre ⊔ W.sim.peakMap (threeAddressSpacePeak pk₁ inp₁.frontier outL₁)) ≤
        threeAddressSpacePeak (spaceMap pk₁) (mapOpIn inp₁ outL₁).frontier (outLenMap outL₁) ∧
      ∀ fin₁ fin₂, W.sim.ExitRel fin₁ fin₂ →
        stateInv (fin₂ .state) ∧ decodeState (fin₂ .state) = fin₁ .state ∧
        decodeOut outL₁ (fin₂ .output) = fin₁ .output

/-! ## Single-call deterministic and distributional lifting helpers -/

private theorem haltsPeak_exists_eq {ι : Type*} [DecidableEq ι]
    {σ : AddressSpaceSig ι} {B : Basis} {r w bound : ℕ} {p : Program σ B r}
    {s : State ι r} {post : AddressSpaceStore ι → (ι → ℕ) → Prop}
    (h : HaltsPeak w p s post bound) :
    ∃ fin pk, post fin pk ∧ HaltsPeak w p s (fun store peak => store = fin ∧ peak = pk) bound := by
  induction h with
  | halt hpc hp => exact ⟨_, _, hp, .halt hpc ⟨rfl, rfl⟩⟩
  | op hpc heval _ ih =>
    obtain ⟨fin, pk, hp, hh⟩ := ih
    refine ⟨fin, _, hp, .op hpc heval (hh.mono (fun _ _ ⟨hs, hq⟩ => ⟨hs, ?_⟩) le_rfl)⟩
    rw [hq]
  | jump hpc _ ih =>
    obtain ⟨fin, pk, hp, hh⟩ := ih
    exact ⟨fin, pk, hp, .jump hpc hh⟩
  | branch hpc _ ih =>
    obtain ⟨fin, pk, hp, hh⟩ := ih
    exact ⟨fin, pk, hp, .branch hpc hh⟩

private theorem evalRand_readOnly_eq {ι : Type*} [DecidableEq ι]
    {σ : AddressSpaceSig ι} {B : Basis} {r w : ℕ} {p : Program σ B r}
    {i : ι} (hro : (σ i).canWrite = false) :
    ∀ (t : ℕ) {s : State ι r} {fin : AddressSpaceStore ι},
      Outcome.halt fin ∈ (evalRand w p t s).support → fin i = s.data.addressSpaces i
  | 0, _, _, h => by simp [evalRand, runRand] at h
  | t + 1, s, fin, h => by
    rw [evalRand, runRand, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h
    obtain ⟨mid, hmid, hrest⟩ := h
    rcases stepRand_next_cases w p s with hf | ⟨fin', hs, hsr⟩ | ⟨s', hs, hsr⟩ |
        ⟨dst, src, hpc, hfit⟩
    · simp only [hf, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmid
      subst hmid
      simp [runRand_faulted] at hrest
    · simp only [hsr, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmid
      subst hmid
      simp only [runRand_halted, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hrest
      exact (Outcome.halt.inj hrest) ▸ congrFun (step_eq_halt_iff.mp hs).2 i
    · simp only [hsr, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmid
      subst hmid
      refine (evalRand_readOnly_eq hro t hrest).trans ?_
      rcases hpc : p[s.pc]? with _ | (o | _ | _ | _ | _) <;> simp only [step, hpc] at hs
      all_goals try contradiction
      · cases hev : o.eval w s.data <;> simp only [hev] at hs
        · cases hs
        · exact Outcome.next.inj hs ▸ Op.eval_readOnly_eq hev hro
      · exact Outcome.next.inj hs ▸ rfl
      · exact Outcome.next.inj hs ▸ rfl
    · rw [show s = ⟨s.pc, s.data⟩ from rfl, eval_stepRand_rand hpc hfit,
        PMF.mem_support_map_iff] at hmid
      obtain ⟨j, _, rfl⟩ := hmid
      exact evalRand_readOnly_eq hro t (s := ⟨s.pc + 1, s.data.set dst j.val⟩) hrest

private theorem execProgramDist_readOnly_eq {ι : Type*} [DecidableEq ι]
    {σ : AddressSpaceSig ι} {B : Basis} {r w : ℕ} {p : Program σ B r}
    {s : State ι r} {pk : ι → ℕ} {T : ℝ≥0∞} {μ : PMF (AddressSpaceStore ι)}
    (h : ExecProgramDist w p s pk T μ) {fin : AddressSpaceStore ι} (hmem : fin ∈ μ.support)
    {i : ι} (hro : (σ i).canWrite = false) :
    fin i = s.data.addressSpaces i := by
  have hne : μ fin ≠ 0 := (PMF.mem_support_iff μ fin).mp hmem
  obtain ⟨t, ht⟩ : ∃ t, evalRand w p t s (.halt fin) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (nonpos_iff_eq_zero.mp ((h.halted_le fin).trans (by simp [hall])))
  exact evalRand_readOnly_eq hro t ((PMF.mem_support_iff _ _).mpr ht)

private theorem codeExecStore_state_frontier_le {rm : ResizeMode} {B : Basis} {r w : ℕ}
    {c : Code (ThreeAddressSpaceSig (.readWrite rm)) B r}
    {st inp : WordRAM.AddressSpace} {outW outL pk : ℕ} {T : ℝ≥0∞} {μ : PMF Store}
    (h : CodeExecStore w c (callStore st inp outW outL)
      (threeAddressSpacePeak pk inp.frontier outL) T μ) :
    st.frontier ≤ pk :=
  SafeWithin.frontier_le (horizon := 0) (fun j _ => h.peakLe j) .state

private theorem haltsPeak_state_frontier_le {rm : ResizeMode} {B : Basis} {r w bound : ℕ}
    {p : Program (ThreeAddressSpaceSig (.readWrite rm)) B r}
    {st inp : WordRAM.AddressSpace} {outW outL pk : ℕ} {fin : Store}
    (h : HaltsPeak w p ⟨0, .init (callStore st inp outW outL)⟩
      (fun store peak => store = fin ∧
        ∀ i, peak i ≤ threeAddressSpacePeak pk inp.frontier outL i) bound) :
    st.frontier ≤ pk := by
  obtain ⟨_, _, ⟨⟨_, hpk⟩, hle⟩, _⟩ := haltsPeak_exists_eq h.le_peak
  exact (hle .state).1.trans (hpk .state)

private theorem lift_call_det {rm₁ rm₂ : ResizeMode} {B₁ B₂ : Basis} {r₁ r₂ w₁ w₂ c ov T : ℕ}
    {p₁ : Program (ThreeAddressSpaceSig (.readWrite rm₁)) B₁ r₁}
    {p₂ : Program (ThreeAddressSpaceSig (.readWrite rm₂)) B₂ r₂}
    {init₁ init₂ fin₁ : Store} {pk₁ pk₂ : ThreeAddressSpacePort → ℕ}
    (W : WrappedSim w₁ w₂ p₁ p₂ (.init init₁) (.init init₂))
    (hc : W.sim.c ≤ c) (hov : W.cPre + W.sim.cHalt ≤ ov + 1)
    (hok : W.sim.peakOk pk₁) (hpk : W.pkPre ⊔ W.sim.peakMap pk₁ ≤ pk₂)
    (he : HaltsPeak w₁ p₁ ⟨0, .init init₁⟩
      (fun store peak => store = fin₁ ∧ ∀ i, peak i ≤ pk₁ i) (T + 1)) :
    ∃ fin₂ : Store,
      HaltsPeak w₂ p₂ ⟨0, .init init₂⟩
        (fun store peak => store = fin₂ ∧ ∀ i, peak i ≤ pk₂ i) (c * T + ov + 1) ∧
      W.sim.ExitRel fin₁ fin₂ := by
  have hh := W.haltsPeak he fun _ _ ⟨_, hle⟩ => W.sim.peakOk_anti hle hok
  obtain ⟨fin₂, q₂, ⟨_, q₁, ⟨rfl, hq₁⟩, hex, hq₂⟩, hpin⟩ := haltsPeak_exists_eq hh
  have hle₂ : q₂ ≤ pk₂ :=
    hq₂.trans ((sup_le_sup_left (W.sim.peakMap_mono hq₁) W.pkPre).trans hpk)
  refine ⟨fin₂, hpin.mono (fun _ _ ⟨hs, hq⟩ => ⟨hs, hq ▸ hle₂⟩) ?_, hex⟩
  rw [add_right_comm, add_comm, add_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right T hc) hov

private def decodeStore (decodeState : WordRAM.AddressSpace → WordRAM.AddressSpace)
    (decodeOut : ℕ → WordRAM.AddressSpace → WordRAM.AddressSpace)
    (inp₁ : WordRAM.AddressSpace) (outL₁ : ℕ) (s₂ : Store) : Store :=
  threeAddressSpaceStore (decodeState (s₂ .state)) inp₁ (decodeOut outL₁ (s₂ .output))

private theorem lift_call_execStore {α : Type*} {rm₁ rm₂ : ResizeMode} {B₁ B₂ : Basis}
    {r₁ r₂ w₁ w₂ outW₁ outL₁ c ov : ℕ} {q k T : ℝ≥0∞}
    {c₁ : Code (ThreeAddressSpaceSig (.readWrite rm₁)) B₁ r₁}
    {c₂ : Code (ThreeAddressSpaceSig (.readWrite rm₂)) B₂ r₂}
    {st₁ inp₁ : WordRAM.AddressSpace} {init₂ : Store}
    {pk₁ pk₂ : ThreeAddressSpacePort → ℕ}
    {stateInv : WordRAM.AddressSpace → Prop}
    {decodeState : WordRAM.AddressSpace → WordRAM.AddressSpace}
    {decodeOut : ℕ → WordRAM.AddressSpace → WordRAM.AddressSpace}
    (W : WrappedSim w₁ w₂ c₁.program c₂.program
      (.init (callStore st₁ inp₁ outW₁ outL₁)) (.init init₂))
    (hc : W.sim.c ≤ c) (hov : W.cPre + W.sim.cHalt ≤ ov + 1) (hq : W.sim.q ≤ q)
    (hk : (c : ℝ≥0∞) / (1 - q) ≤ k)
    (hok : W.sim.peakOk pk₁) (hpk : W.pkPre ⊔ W.sim.peakMap pk₁ ≤ pk₂)
    (hexit : ∀ fin₁ fin₂, W.sim.ExitRel fin₁ fin₂ →
      stateInv (fin₂ .state) ∧ decodeState (fin₂ .state) = fin₁ .state ∧
      decodeOut outL₁ (fin₂ .output) = fin₁ .output)
    {μ₁ : PMF α} (proj : α → Store) (setStore : α → Store → α)
    (hproj : ∀ a s₂, proj (setStore a s₂) = s₂)
    (hset_id : ∀ a, setStore a (proj a) = a)
    (hset_idem : ∀ a s₂ s₂', setStore (setStore a s₂) s₂' = setStore a s₂')
    (he : CodeExecStore w₁ c₁ (callStore st₁ inp₁ outW₁ outL₁) pk₁ T (μ₁.map proj)) :
    let decS := decodeStore decodeState decodeOut inp₁ outL₁
    ∃ μ₂ : PMF α,
      CodeExecStore w₂ c₂ init₂ pk₂ (k * T + (ov : ℝ≥0∞)) (μ₂.map proj) ∧
      RepInv μ₂ μ₁ (fun a => setStore a (decS (proj a))) (fun a => stateInv (proj a .state)) := by
  intro decS
  obtain ⟨ν₂, he₂, hrep₂⟩ := W.execProgramDist_of_decode (decode := decS)
    (exitInv := fun s₂ => stateInv (s₂ .state)) he hok fun fin₁ hmem fin₂ hex => by
      obtain ⟨hinv, hst, hout⟩ := hexit fin₁ fin₂ hex
      have hin : fin₁ .input = inp₁ := execProgramDist_readOnly_eq he hmem (i := .input) rfl
      refine ⟨?_, hinv⟩
      funext p
      rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · exact hst
      · exact hin.symm
      · exact hout
  have hexp : W.sim.expFactor ≤ k :=
    (ENNReal.div_le_div (Nat.cast_le.mpr hc) (tsub_le_tsub_left hq 1)).trans hk
  have htime : (W.cPre : ℝ≥0∞) + W.sim.expFactor * T + (W.sim.cHalt : ℝ≥0∞) ≤
      k * T + (ov : ℝ≥0∞) + 1 := by
    calc (W.cPre : ℝ≥0∞) + W.sim.expFactor * T + (W.sim.cHalt : ℝ≥0∞)
        = W.sim.expFactor * T + ((W.cPre + W.sim.cHalt : ℕ) : ℝ≥0∞) := by
          rw [Nat.cast_add, add_comm (W.cPre : ℝ≥0∞), add_assoc]
      _ ≤ k * T + ((ov + 1 : ℕ) : ℝ≥0∞) :=
          add_le_add (mul_le_mul_left hexp T) (Nat.cast_le.mpr hov)
      _ = k * T + (ov : ℝ≥0∞) + 1 := by rw [Nat.cast_add, Nat.cast_one, add_assoc]
  let pb := pmfPullback μ₁ ν₂ proj decS
  let μ₂ : PMF α := pb.map fun p => setStore p.1 p.2
  have hmap_snd : μ₂.map proj = ν₂ := by
    simpa only [μ₂, PMF.map_comp, Function.comp_def, hproj] using
      pmfPullback_map_snd μ₁ ν₂ proj decS
  refine ⟨μ₂, hmap_snd.symm ▸ (he₂.mono_peak hpk).mono htime, ?_, fun _ ha => ?_⟩
  · rw [PMF.map_comp, ← pmfPullback_map_fst μ₁ ν₂ proj decS hrep₂.map_eq]
    refine map_congr_on_support pb _ _ fun ⟨a, s₂⟩ hp => ?_
    have hfg : proj a = decS s₂ := (pmfPullback_support hrep₂.map_eq hp).2.2
    simp only [Function.comp_apply, hproj, hset_idem, ← hfg, hset_id]
  · supp_cases ha [μ₂] with ⟨⟨_, s₂⟩, hp, rfl⟩
    rw [hproj]
    exact hrep₂.support_inv s₂ (pmfPullback_support hrep₂.map_eq hp).2.1

/-! ## Generic certificate lifters -/

namespace DSSim

section LiftDet

variable {rm₁ rm₂ : ResizeMode} {B₁ B₂ : Basis} {r₁ r₂ w₁ w₂ sw₁ sw₂ outW₂ : ℕ}
  {P₁ : DSCode rm₁ B₁ r₁} {P₂ : DSCode rm₂ B₂ r₂}
  {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}

private theorem liftDet_init_exec
    (C : StateTransitionImpl P₁ D w₁ sw₁ s₀)
    (M : DSSim w₁ w₂ sw₁ sw₂ C.outWidth outW₂ P₁ P₂
      C.initFrontier C.initPeak C.initOutLen C.initInput)
    (hinit_fit : Fits w₂ M.initPk₂ → Fits w₁ C.initPeak)
    (hfit₂ : Fits w₂ M.initPk₂) :
    ∃ fin₂ : Store,
      HaltsPeak w₂ P₂.initProg
        ⟨0, .init (callStore (zeroAddressSpace sw₂ M.initFr₂) M.initIn₂ outW₂
          (M.outLenMap C.initOutLen))⟩
        (fun store peak => store = fin₂ ∧
          ∀ p, peak p ≤ threeAddressSpacePeak M.initPk₂ M.initIn₂.frontier
            (M.outLenMap C.initOutLen) p)
        (M.cInit * C.initTime + M.ovInit + 1) ∧
      (M.stateInv (fin₂ .state) ∧ C.rep s₀ (M.decodeState (fin₂ .state))) ∧
      M.cOp * C.potential (M.decodeState (fin₂ .state)) ≤ M.cOp * C.initPotential := by
  have hfit₁ := hinit_fit hfit₂
  obtain ⟨fin₁, he₁, hrep₁, hpot₁⟩ := C.init_exec hfit₁
  obtain ⟨W, hc, hov, _, hok, hpk, hexit⟩ :=
    M.init_sim C.initInput_bounded (haltsPeak_state_frontier_le he₁) hfit₂ hfit₁
  obtain ⟨fin₂, he₂, hex⟩ := lift_call_det W hc hov hok hpk he₁
  obtain ⟨hinv, hst, _⟩ := hexit fin₁ fin₂ hex
  exact ⟨fin₂, he₂, ⟨hinv, hst.symm ▸ hrep₁⟩, hst.symm ▸ Nat.mul_le_mul_left M.cOp hpot₁⟩

private theorem liftDet_step_exec
    (C : StateTransitionImpl P₁ D w₁ sw₁ s₀)
    (M : DSSim w₁ w₂ sw₁ sw₂ C.outWidth outW₂ P₁ P₂
      C.initFrontier C.initPeak C.initOutLen C.initInput)
    (hop_ok : ∀ s st₁ o, C.rep s st₁ → D.valid s o →
      Fits w₂ (M.spaceMap (C.peakSpaceBound s o)) →
      Fits w₁ (C.peakSpaceBound s o) ∧
        M.opCallOk st₁ (C.encodeOp o) (C.outLen o) (C.peakSpaceBound s o))
    {s : D.State} {st₂ : WordRAM.AddressSpace} (o : D.Op)
    (hr : M.stateInv st₂ ∧ C.rep s (M.decodeState st₂))
    (hv : D.valid s o) (hfit₂ : Fits w₂ (M.spaceMap (C.peakSpaceBound s o))) :
    ∃ (fin₂ : Store) (s' : D.State) (a : D.Result o) (n₂ : ℕ),
      HaltsPeak w₂ P₂.opProg
        ⟨0, .init (callStore st₂ (M.mapOpIn (C.encodeOp o) (C.outLen o)) outW₂
          (M.outLenMap (C.outLen o)))⟩
        (fun store peak => store = fin₂ ∧
          ∀ p, peak p ≤ threeAddressSpacePeak (M.spaceMap (C.peakSpaceBound s o))
            (M.mapOpIn (C.encodeOp o) (C.outLen o)).frontier (M.outLenMap (C.outLen o)) p)
        (n₂ + 1) ∧
      D.step s o s' a ∧
      C.decodeOp o (M.decodeOut (C.outLen o) (fin₂ .output)) = some a ∧
      (M.stateInv (fin₂ .state) ∧ C.rep s' (M.decodeState (fin₂ .state))) ∧
      n₂ + M.cOp * C.potential (M.decodeState (fin₂ .state)) ≤
        (M.cOp * C.charge s o + M.ovOp) + M.cOp * C.potential (M.decodeState st₂) := by
  obtain ⟨hinv, hrep₁⟩ := hr
  obtain ⟨hfit₁, hcall⟩ := hop_ok s (M.decodeState st₂) o hrep₁ hv hfit₂
  obtain ⟨hb₁, hw₁⟩ := C.bounded hrep₁
  obtain ⟨fin₁, s', a, n₁, he₁, hstep, hdec, hrep₁', hpot₁⟩ := C.step_exec o hrep₁ hv hfit₁
  obtain ⟨W, hc, hov, _, hok, hpk, hexit⟩ :=
    M.op_sim hinv hb₁ hw₁ (haltsPeak_state_frontier_le he₁) (C.encodeOp_bounded o hv)
      hcall hfit₂ hfit₁
  obtain ⟨fin₂, he₂, hex⟩ := lift_call_det W hc hov hok hpk he₁
  obtain ⟨hinv', hst, hout⟩ := hexit fin₁ fin₂ hex
  refine ⟨fin₂, s', a, M.cOp * n₁ + M.ovOp, he₂, hstep, hout.symm ▸ hdec,
    ⟨hinv', hst.symm ▸ hrep₁'⟩, ?_⟩
  rw [hst, add_right_comm (M.cOp * n₁), add_right_comm (M.cOp * C.charge s o),
    ← Nat.mul_add, ← Nat.mul_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left M.cOp hpot₁) M.ovOp

/-- Lift a deterministic `StateTransitionImpl` certificate along a `DSSim`. Computable and
independent of `M.qInit` and `M.qOp`; scales `potential` and `initPotential` by `M.cOp`, sets
`initTime := M.cInit * C.initTime + M.ovInit` and `charge s o := M.cOp * C.charge s o + M.ovOp`,
and takes `rep s st₂ := M.stateInv st₂ ∧ C.rep s (M.decodeState st₂)`. -/
@[expose] def liftDet
    (C : StateTransitionImpl P₁ D w₁ sw₁ s₀)
    (M : DSSim w₁ w₂ sw₁ sw₂ C.outWidth outW₂ P₁ P₂
      C.initFrontier C.initPeak C.initOutLen C.initInput)
    (hinit_fit : Fits w₂ M.initPk₂ → Fits w₁ C.initPeak)
    (hop_ok : ∀ s st₁ o, C.rep s st₁ → D.valid s o →
      Fits w₂ (M.spaceMap (C.peakSpaceBound s o)) →
      Fits w₁ (C.peakSpaceBound s o) ∧
        M.opCallOk st₁ (C.encodeOp o) (C.outLen o) (C.peakSpaceBound s o)) :
    StateTransitionImpl P₂ D w₂ sw₂ s₀ where
  spaceBound s := M.spaceMap (C.spaceBound s)
  peakSpaceBound s o := M.spaceMap (C.peakSpaceBound s o)
  initFrontier := M.initFr₂
  initPeak := M.initPk₂
  initTime := M.cInit * C.initTime + M.ovInit
  initPotential := M.cOp * C.initPotential
  charge s o := M.cOp * C.charge s o + M.ovOp
  rep s st₂ := M.stateInv st₂ ∧ C.rep s (M.decodeState st₂)
  potential st₂ := M.cOp * C.potential (M.decodeState st₂)
  outWidth := outW₂
  initInput := M.initIn₂
  initOutLen := M.outLenMap C.initOutLen
  encodeOp o := M.mapOpIn (C.encodeOp o) (C.outLen o)
  outLen o := M.outLenMap (C.outLen o)
  decodeOp o out₂ := C.decodeOp o (M.decodeOut (C.outLen o) out₂)
  initInput_bounded := M.initIn₂_bounded C.initInput_bounded
  encodeOp_bounded o hv := M.mapOpIn_bounded (C.encodeOp_bounded o hv)
  bounded := fun ⟨hinv, hrep⟩ =>
    let ⟨hb, hw⟩ := C.bounded hrep
    M.state_bounded hinv hb hw
  frontier_le := fun ⟨hinv, hrep⟩ =>
    (M.state_frontier_le hinv).trans (M.spaceMap_mono (C.frontier_le hrep))
  init_exec hfit₂ := by exact M.liftDet_init_exec C hinit_fit hfit₂
  step_exec o hr hv hfit₂ := by exact M.liftDet_step_exec C hop_ok o hr hv hfit₂

end LiftDet

section LiftRand

variable {rm₁ rm₂ : ResizeMode} {B₁ B₂ : Basis} {r₁ r₂ w₁ w₂ sw₁ sw₂ outW₂ : ℕ}
  {P₁ : DSCode rm₁ B₁ r₁} {P₂ : DSCode rm₂ B₂ r₂}

private theorem lift_init_execStore {α : Type*} {outW₁ initFr₁ initPk₁ initOutLen₁ : ℕ}
    {initIn₁ : WordRAM.AddressSpace}
    (M : DSSim w₁ w₂ sw₁ sw₂ outW₁ outW₂ P₁ P₂ initFr₁ initPk₁ initOutLen₁ initIn₁)
    {kInit T : ℝ≥0∞} (hkInit : (M.cInit : ℝ≥0∞) / (1 - M.qInit) ≤ kInit)
    (hinitIn : initIn₁.Bounded) (hfit₂ : Fits w₂ M.initPk₂) (hfit₁ : Fits w₁ initPk₁)
    {μ₁ : PMF α} (proj : α → Store) (setStore : α → Store → α)
    (hproj : ∀ a s₂, proj (setStore a s₂) = s₂)
    (hset_id : ∀ a, setStore a (proj a) = a)
    (hset_idem : ∀ a s₂ s₂', setStore (setStore a s₂) s₂' = setStore a s₂')
    (he : CodeExecStore w₁ P₁.initCode
      (callStore (zeroAddressSpace sw₁ initFr₁) initIn₁ outW₁ initOutLen₁)
      (threeAddressSpacePeak initPk₁ initIn₁.frontier initOutLen₁) T (μ₁.map proj)) :
    let decS := decodeStore M.decodeState M.decodeOut initIn₁ initOutLen₁
    ∃ μ₂ : PMF α,
      CodeExecStore w₂ P₂.initCode
        (callStore (zeroAddressSpace sw₂ M.initFr₂) M.initIn₂ outW₂ (M.outLenMap initOutLen₁))
        (threeAddressSpacePeak M.initPk₂ M.initIn₂.frontier (M.outLenMap initOutLen₁))
        (kInit * T + (M.ovInit : ℝ≥0∞)) (μ₂.map proj) ∧
      RepInv μ₂ μ₁ (fun a => setStore a (decS (proj a))) (fun a => M.stateInv (proj a .state)) := by
  obtain ⟨W, hc, hov, hq, hok, hpk, hexit⟩ :=
    M.init_sim hinitIn (codeExecStore_state_frontier_le he) hfit₂ hfit₁
  exact lift_call_execStore W hc hov hq hkInit hok hpk hexit proj setStore hproj hset_id
    hset_idem he

private theorem lift_op_execStore {α : Type*} {outW₁ initFr₁ initPk₁ initOutLen₁ outL₁ pk₁ : ℕ}
    {initIn₁ st₂ inp₁ : WordRAM.AddressSpace}
    (M : DSSim w₁ w₂ sw₁ sw₂ outW₁ outW₂ P₁ P₂ initFr₁ initPk₁ initOutLen₁ initIn₁)
    {kOp T : ℝ≥0∞} (hkOp : (M.cOp : ℝ≥0∞) / (1 - M.qOp) ≤ kOp)
    (hinv : M.stateInv st₂) (hb₁ : (M.decodeState st₂).Bounded)
    (hw₁ : (M.decodeState st₂).width = sw₁) (hinp : inp₁.Bounded)
    (hcall : M.opCallOk (M.decodeState st₂) inp₁ outL₁ pk₁)
    (hfit₂ : Fits w₂ (M.spaceMap pk₁)) (hfit₁ : Fits w₁ pk₁)
    {μ₁ : PMF α} (proj : α → Store) (setStore : α → Store → α)
    (hproj : ∀ a s₂, proj (setStore a s₂) = s₂)
    (hset_id : ∀ a, setStore a (proj a) = a)
    (hset_idem : ∀ a s₂ s₂', setStore (setStore a s₂) s₂' = setStore a s₂')
    (he : CodeExecStore w₁ P₁.opCode
      (callStore (M.decodeState st₂) inp₁ outW₁ outL₁)
      (threeAddressSpacePeak pk₁ inp₁.frontier outL₁) T (μ₁.map proj)) :
    let decS := decodeStore M.decodeState M.decodeOut inp₁ outL₁
    ∃ μ₂ : PMF α,
      CodeExecStore w₂ P₂.opCode
        (callStore st₂ (M.mapOpIn inp₁ outL₁) outW₂ (M.outLenMap outL₁))
        (threeAddressSpacePeak (M.spaceMap pk₁) (M.mapOpIn inp₁ outL₁).frontier
          (M.outLenMap outL₁))
        (kOp * T + (M.ovOp : ℝ≥0∞)) (μ₂.map proj) ∧
      RepInv μ₂ μ₁ (fun a => setStore a (decS (proj a))) (fun a => M.stateInv (proj a .state)) := by
  obtain ⟨W, hc, hov, hq, hok, hpk, hexit⟩ :=
    M.op_sim hinv hb₁ hw₁ (codeExecStore_state_frontier_le he) hinp hcall hfit₂ hfit₁
  exact lift_call_execStore W hc hov hq hkOp hok hpk hexit proj setStore hproj hset_id
    hset_idem he

variable {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}

private theorem liftRand_init_exec
    (C : Randomized.StateTransitionImpl P₁ D w₁ sw₁ s₀)
    (M : DSSim w₁ w₂ sw₁ sw₂ C.outWidth outW₂ P₁ P₂
      C.initFrontier C.initPeak C.initOutLen C.initInput)
    (kInit : ℝ≥0∞) (kOp : ℕ)
    (hkInit : (M.cInit : ℝ≥0∞) / (1 - M.qInit) ≤ kInit)
    (hinit_fit : Fits w₂ M.initPk₂ → Fits w₁ C.initPeak)
    (hfit₂ : Fits w₂ M.initPk₂) :
    ∃ ν₀' : PMF (C.Seed × Store),
      CodeExecStore w₂ P₂.initCode
        (callStore (zeroAddressSpace sw₂ M.initFr₂) M.initIn₂ outW₂ (M.outLenMap C.initOutLen))
        (threeAddressSpacePeak M.initPk₂ M.initIn₂.frontier (M.outLenMap C.initOutLen))
        (kInit * C.initTime + (M.ovInit : ℝ≥0∞)) (ν₀'.map Prod.snd) ∧
      (∀ θ, (ν₀'.map Prod.fst) θ ≤ C.seedSlack * C.seedLaw s₀ θ) ∧
      ∀ p ∈ ν₀'.support,
        (M.stateInv (p.2 .state) ∧ C.rep p.1 s₀ (M.decodeState (p.2 .state))) ∧
        kOp * C.potential p.1 (M.decodeState (p.2 .state)) ≤ kOp * C.initPotential := by
  have hfit₁ := hinit_fit hfit₂
  obtain ⟨ν₀, he₁, hseed, hsupp⟩ := C.init_exec hfit₁
  obtain ⟨ν₀', he₂, hrep⟩ := M.lift_init_execStore hkInit C.initInput_bounded hfit₂ hfit₁
    Prod.snd (fun p s₂ => (p.1, s₂)) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) he₁
  refine ⟨ν₀', he₂, fun θ => ?_, fun p hp => ?_⟩
  · have hfst : ν₀'.map Prod.fst = ν₀.map Prod.fst := by
      rw [← hrep.map_eq, PMF.map_comp]
      rfl
    exact hfst ▸ hseed θ
  · have hm := hrep.map_eq ▸ (PMF.mem_support_map_iff _ ν₀' _).mpr ⟨p, hp, rfl⟩
    obtain ⟨hr, hpot⟩ := hsupp _ hm
    exact ⟨⟨hrep.support_inv p hp, hr⟩, Nat.mul_le_mul_left kOp hpot⟩

private theorem liftRand_step_exec
    (C : Randomized.StateTransitionImpl P₁ D w₁ sw₁ s₀)
    (M : DSSim w₁ w₂ sw₁ sw₂ C.outWidth outW₂ P₁ P₂
      C.initFrontier C.initPeak C.initOutLen C.initInput)
    (kOp : ℕ) (hkOp : (M.cOp : ℝ≥0∞) / (1 - M.qOp) ≤ kOp)
    (hop_ok : ∀ θ s st₁ o, C.rep θ s st₁ → D.valid s o →
      Fits w₂ (M.spaceMap (C.peakSpaceBound s o)) →
      (C.singleState → 0 < C.seedSlack * C.seedLaw s θ) →
      Fits w₁ (C.peakSpaceBound s o) ∧
        (st₁.frontier ≤ C.peakSpaceBound s o →
          (∃ (T : ℝ≥0∞) (μ : PMF Store),
            CodeExecStore w₁ P₁.opCode
              (callStore st₁ (C.encodeOp o) C.outWidth (C.outLen o))
              (threeAddressSpacePeak (C.peakSpaceBound s o) (C.encodeOp o).frontier
                (C.outLen o)) T μ) →
          M.opCallOk st₁ (C.encodeOp o) (C.outLen o) (C.peakSpaceBound s o)))
    (o : D.Op) (ν' : PMF (CoupledState C.Seed D.State WordRAM.AddressSpace))
    (hsingle' : C.singleState → ∃ s, ∀ t ∈ ν'.support, t.state = s)
    (hseed' : ∀ s, (∀ t ∈ ν'.support, t.state = s) →
      ∀ θ, (ν'.map CoupledState.seed) θ ≤ C.seedSlack * C.seedLaw s θ)
    (hsupp' : ∀ t ∈ ν'.support,
      D.valid t.state o ∧ (M.stateInv t.data ∧ C.rep t.seed t.state (M.decodeState t.data)) ∧
        Fits w₂ (M.spaceMap (C.peakSpaceBound t.state o))) :
    ∃ (μ' : CoupledState C.Seed D.State WordRAM.AddressSpace →
        PMF (CoupledState C.Seed D.State Store))
      (T' : CoupledState C.Seed D.State WordRAM.AddressSpace → ℝ≥0∞),
      (∀ t ∈ ν'.support,
        CodeExecStore w₂ P₂.opCode
          (callStore t.data (M.mapOpIn (C.encodeOp o) (C.outLen o)) outW₂
            (M.outLenMap (C.outLen o)))
          (threeAddressSpacePeak (M.spaceMap (C.peakSpaceBound t.state o))
            (M.mapOpIn (C.encodeOp o) (C.outLen o)).frontier (M.outLenMap (C.outLen o)))
          (T' t) ((μ' t).map CoupledState.data) ∧
        ∀ q ∈ (μ' t).support, ∃ a : D.Result o,
          D.step t.state o q.state a ∧
          C.decodeOp o (M.decodeOut (C.outLen o) (q.data .output)) = some a ∧
          M.stateInv (q.data .state) ∧ C.rep q.seed q.state (M.decodeState (q.data .state))) ∧
      (∀ s', (∀ q ∈ (ν'.bind μ').support, q.state = s') →
        ∀ θ', ((ν'.bind μ').map CoupledState.seed) θ' ≤ C.seedSlack * C.seedLaw s' θ') ∧
      (C.singleState → ∃ s', ∀ q ∈ (ν'.bind μ').support, q.state = s') ∧
      (∑' t, ν' t * (T' t + ∑' q, μ' t q *
          ((kOp * C.potential q.seed (M.decodeState (q.data .state)) : ℕ) : ℝ≥0∞))) ≤
        ∑' t, ν' t * (((kOp * C.charge t.state o + M.ovOp : ℕ) : ℝ≥0∞) +
          ((kOp * C.potential t.seed (M.decodeState t.data) : ℕ) : ℝ≥0∞)) := by
  classical
  let lower (t : CoupledState C.Seed D.State WordRAM.AddressSpace) :
      CoupledState C.Seed D.State WordRAM.AddressSpace := ⟨t.seed, t.state, M.decodeState t.data⟩
  let decQ (q : CoupledState C.Seed D.State Store) : CoupledState C.Seed D.State Store :=
    ⟨q.seed, q.state, decodeStore M.decodeState M.decodeOut (C.encodeOp o) (C.outLen o) q.data⟩
  have hpos {t} (ht : t ∈ ν'.support) (hss : C.singleState) :=
    let ⟨_, hs⟩ := hsingle' hss
    (pos_iff_ne_zero.mpr <| (PMF.mem_support_iff _ _).mp <|
      (PMF.mem_support_map_iff CoupledState.seed ν' _).mpr ⟨t, ht, rfl⟩).trans_le
      (hseed' t.state (fun u hu => (hs u hu).trans (hs t ht).symm) t.seed)
  obtain ⟨μ, T, hstep, hseed, hsingle, hamort⟩ := C.step_exec o (ν'.map lower)
    (SingleStateSupport.map lower (fun _ => rfl) hsingle')
    (SeedConstraint.Holds.map (sc := .stateConditional C.seedLaw C.seedSlack)
      lower (fun _ => rfl) (fun _ => rfl) hseed')
    (fun _ ht =>
      let ⟨t, ht', he⟩ := (PMF.mem_support_map_iff lower ν' _).mp ht
      let ⟨hv, ⟨_, hr⟩, hfit₂⟩ := hsupp' t ht'
      he ▸ ⟨hv, hr, (hop_ok t.seed t.state (M.decodeState t.data) o hr hv hfit₂ (hpos ht')).1⟩)
  have hmem {t} (ht : t ∈ ν'.support) := (PMF.mem_support_map_iff lower ν' _).mpr ⟨t, ht, rfl⟩
  have hex (t) (ht : t ∈ ν'.support) :=
    let ⟨hv, ⟨hinv, hr⟩, hfit₂⟩ := hsupp' t ht
    let ⟨hfit₁, hcall⟩ := hop_ok t.seed t.state (M.decodeState t.data) o hr hv hfit₂ (hpos ht)
    let he := (hstep (lower t) (hmem ht)).1
    let ⟨hb₁, hw₁⟩ := C.bounded hr
    M.lift_op_execStore hkOp hinv hb₁ hw₁ (C.encodeOp_bounded o hv)
      (hcall (codeExecStore_state_frontier_le he) ⟨_, _, he⟩) hfit₂ hfit₁
      CoupledState.data (fun q s₂ => ⟨q.seed, q.state, s₂⟩)
      (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) he
  have : Nonempty _ := ⟨(hex _ ν'.support_nonempty.choose_spec).choose⟩
  choose! μ' hμ' using hex
  have hbind : (ν'.bind μ').map decQ = (ν'.map lower).bind μ :=
    ((RepInv.of_eq (d₁ := ν') (rep := lower) rfl).bind fun t ht _ => (hμ' t ht).2).map_eq
  refine ⟨μ', fun t => (kOp : ℝ≥0∞) * T (lower t) + M.ovOp,
    fun t ht => ⟨(hμ' t ht).1, fun q hq => ?_⟩, fun s' hs' θ' => ?_,
    fun hss => let ⟨s', hs'⟩ := hsingle hss
      ⟨s', fun q hq => hs' (decQ q) (hbind ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨q, hq, rfl⟩)⟩, ?_⟩
  · have hqm := (hμ' t ht).2.map_eq ▸ (PMF.mem_support_map_iff decQ (μ' t) _).mpr ⟨q, hq, rfl⟩
    obtain ⟨a, hst, hdec, hr'⟩ := (hstep (lower t) (hmem ht)).2 (decQ q) hqm
    exact ⟨a, hst, hdec, (hμ' t ht).2.support_inv q hq, hr'⟩
  · have hsd : (ν'.bind μ').map CoupledState.seed =
        ((ν'.map lower).bind μ).map CoupledState.seed :=
      ((congrArg (PMF.map CoupledState.seed) hbind.symm).trans (PMF.map_comp ..)).symm
    exact hsd ▸ hseed s' (fun _ hq =>
      let ⟨q', hq', he⟩ := (PMF.mem_support_map_iff _ _ _).mp (hbind ▸ hq)
      he ▸ hs' q' hq') θ'
  · let Φ (q : CoupledState C.Seed D.State Store) : ℝ≥0∞ := C.potential q.seed (q.data .state)
    refine (tsum_mul_congr_support ν' (g := fun t =>
      (kOp : ℝ≥0∞) * (T (lower t) + ∑' q, μ (lower t) q * Φ q) + M.ovOp) fun t ht => ?_).trans_le ?_
    · rw [show (∑' q, μ' t q * ((kOp * C.potential q.seed (M.decodeState (q.data .state)) : ℕ) :
          ℝ≥0∞)) = (kOp : ℝ≥0∞) * ∑' q, μ (lower t) q * Φ q from by
        rw [← (hμ' t ht).2.map_eq, tsum_map_mul, ← ENNReal.tsum_mul_left]
        simp_rw [Nat.cast_mul, mul_left_comm _ (kOp : ℝ≥0∞), Φ]
        rfl, mul_add, add_right_comm]
    · rw [tsum_map_mul, tsum_map_mul] at hamort
      rw [tsum_mul_affine]
      refine (add_le_add (mul_le_mul_right hamort _) le_rfl).trans_eq ?_
      rw [← tsum_mul_affine]
      exact tsum_congr fun t => congrArg (ν' t * ·) (by
        simp only [lower, Nat.cast_add, Nat.cast_mul, mul_add, add_right_comm])

/-- Lift a seed-coupled `Randomized.StateTransitionImpl` certificate along a `DSSim`, given upper
bounds `kInit : ℝ≥0∞` on `(M.cInit : ℝ≥0∞) / (1 - M.qInit)` and `kOp : ℕ` on
`(M.cOp : ℝ≥0∞) / (1 - M.qOp)`. Preserves `Seed`, `seedLaw`, `seedSlack`, and `singleState`, scales
`potential` and `initPotential` by `kOp`, and sets `initTime := kInit * C.initTime + M.ovInit` and
`charge s o := kOp * C.charge s o + M.ovOp`. Valid for all expected times in `ℝ≥0∞`, including `⊤`.
-/
@[expose] noncomputable def liftRand
    (C : Randomized.StateTransitionImpl P₁ D w₁ sw₁ s₀)
    (M : DSSim w₁ w₂ sw₁ sw₂ C.outWidth outW₂ P₁ P₂
      C.initFrontier C.initPeak C.initOutLen C.initInput)
    (kInit : ℝ≥0∞) (kOp : ℕ)
    (hkInit : (M.cInit : ℝ≥0∞) / (1 - M.qInit) ≤ kInit)
    (hkOp : (M.cOp : ℝ≥0∞) / (1 - M.qOp) ≤ kOp)
    (hinit_fit : Fits w₂ M.initPk₂ → Fits w₁ C.initPeak)
    (hop_ok : ∀ θ s st₁ o, C.rep θ s st₁ → D.valid s o →
      Fits w₂ (M.spaceMap (C.peakSpaceBound s o)) →
      (C.singleState → 0 < C.seedSlack * C.seedLaw s θ) →
      Fits w₁ (C.peakSpaceBound s o) ∧
        (st₁.frontier ≤ C.peakSpaceBound s o →
          (∃ (T : ℝ≥0∞) (μ : PMF (AddressSpaceStore ThreeAddressSpacePort)),
            CodeExecStore w₁ P₁.opCode
              (callStore st₁ (C.encodeOp o) C.outWidth (C.outLen o))
              (threeAddressSpacePeak (C.peakSpaceBound s o) (C.encodeOp o).frontier
                (C.outLen o)) T μ) →
          M.opCallOk st₁ (C.encodeOp o) (C.outLen o) (C.peakSpaceBound s o))) :
    Randomized.StateTransitionImpl P₂ D w₂ sw₂ s₀ where
  Seed := C.Seed
  seedLaw := C.seedLaw
  seedSlack := C.seedSlack
  seedSlack_ne_top := C.seedSlack_ne_top
  spaceBound s := M.spaceMap (C.spaceBound s)
  peakSpaceBound s o := M.spaceMap (C.peakSpaceBound s o)
  initFrontier := M.initFr₂
  initPeak := M.initPk₂
  initTime := kInit * C.initTime + (M.ovInit : ℝ≥0∞)
  initPotential := kOp * C.initPotential
  charge s o := kOp * C.charge s o + M.ovOp
  rep θ s st₂ := M.stateInv st₂ ∧ C.rep θ s (M.decodeState st₂)
  potential θ st₂ := kOp * C.potential θ (M.decodeState st₂)
  outWidth := outW₂
  initInput := M.initIn₂
  initOutLen := M.outLenMap C.initOutLen
  encodeOp o := M.mapOpIn (C.encodeOp o) (C.outLen o)
  outLen o := M.outLenMap (C.outLen o)
  decodeOp o out₂ := C.decodeOp o (M.decodeOut (C.outLen o) out₂)
  initInput_bounded := M.initIn₂_bounded C.initInput_bounded
  encodeOp_bounded o hv := M.mapOpIn_bounded (C.encodeOp_bounded o hv)
  bounded := fun ⟨hinv, hrep⟩ =>
    let ⟨hb, hw⟩ := C.bounded hrep
    M.state_bounded hinv hb hw
  frontier_le := fun ⟨hinv, hrep⟩ =>
    (M.state_frontier_le hinv).trans (M.spaceMap_mono (C.frontier_le hrep))
  singleState := C.singleState
  init_exec hfit₂ := by exact M.liftRand_init_exec C kInit kOp hkInit hinit_fit hfit₂
  step_exec o ν' hsingle' hseed' hsupp' := by
    exact M.liftRand_step_exec C kOp hkOp hop_ok o ν' hsingle' hseed' hsupp'

end LiftRand

section LiftObliv

variable {rm₁ rm₂ : ResizeMode} {B₁ B₂ : Basis} {r₁ r₂ w₁ w₂ sw₁ sw₂ outW₂ : ℕ}
  {P₁ : DSCode rm₁ B₁ r₁} {P₂ : DSCode rm₂ B₂ r₂}
  {S : ObliviousSequenceSpec.{u, v}}

private theorem liftExecSteps {outW₁ initFr₁ initPk₁ initOutLen₁ : ℕ}
    {initIn₁ : WordRAM.AddressSpace} {Latent : Type z}
    (M : DSSim w₁ w₂ sw₁ sw₂ outW₁ outW₂ P₁ P₂ initFr₁ initPk₁ initOutLen₁ initIn₁)
    {spaceBound : List S.Op → ℕ} {peakSpaceBound : List S.Op → S.Op → ℕ}
    {encodeOp : S.Op → WordRAM.AddressSpace} {outLen : S.Op → ℕ}
    {decodeOp : (o : S.Op) → WordRAM.AddressSpace → Option (S.Result o)}
    {kOp : ℕ} (hkOp : (M.cOp : ℝ≥0∞) / (1 - M.qOp) ≤ kOp)
    {prefOps remOps : List S.Op}
    {ν_init ν ν_final : PMF (SeqOutcome Latent S.Result Store)} {T_pref T_ops : ℝ≥0∞}
    (hex : Randomized.ExecSteps P₁ S Latent w₁ sw₁ outW₁ spaceBound peakSpaceBound encodeOp outLen
      decodeOp prefOps remOps ν ν_final T_ops)
    (hreach : Randomized.ExecSteps P₁ S Latent w₁ sw₁ outW₁ spaceBound peakSpaceBound encodeOp
      outLen decodeOp [] prefOps ν_init ν T_pref)
    (hfit₂ : ObliviousPeakFits w₂ (fun p o => M.spaceMap (peakSpaceBound p o)) prefOps remOps)
    (hfit₁ : ObliviousPeakFits w₁ peakSpaceBound prefOps remOps)
    (hok : ∀ pref o st₁, pref ++ [o] <+: prefOps ++ remOps →
      st₁.Bounded → st₁.width = sw₁ → (encodeOp o).Bounded →
      (∃ (T : ℝ≥0∞) (μ : PMF Store), CodeExecStore w₁ P₁.opCode
        (callStore st₁ (encodeOp o) outW₁ (outLen o))
        (threeAddressSpacePeak (peakSpaceBound pref o) (encodeOp o).frontier (outLen o)) T μ) →
      (∃ ν_p T_p t, Randomized.ExecSteps P₁ S Latent w₁ sw₁ outW₁ spaceBound peakSpaceBound
        encodeOp outLen decodeOp [] pref ν_init ν_p T_p ∧
        t ∈ ν_p.support ∧ t.data .state = st₁) →
      M.opCallOk st₁ (encodeOp o) (outLen o) (peakSpaceBound pref o))
    {dec : Store → Store} (hdec_st : ∀ s₂, dec s₂ .state = M.decodeState (s₂ .state))
    {ν' : PMF (SeqOutcome Latent S.Result Store)}
    (hrep : RepInv ν' ν (fun t' => ⟨t'.latent, dec t'.data, t'.transcript⟩)
      (fun t' => M.stateInv (t'.data .state))) :
    ∃ ν_final' : PMF (SeqOutcome Latent S.Result Store),
      Randomized.ExecSteps P₂ S Latent w₂ sw₂ outW₂
        (fun p => M.spaceMap (spaceBound p)) (fun p o => M.spaceMap (peakSpaceBound p o))
        (fun o => M.mapOpIn (encodeOp o) (outLen o)) (fun o => M.outLenMap (outLen o))
        (fun o out₂ => decodeOp o (M.decodeOut (outLen o) out₂))
        prefOps remOps ν' ν_final'
        ((kOp : ℝ≥0∞) * T_ops + ((remOps.length * M.ovOp : ℕ) : ℝ≥0∞)) ∧
      ν_final'.map SeqOutcome.transcript = ν_final.map SeqOutcome.transcript := by
  classical
  induction hex generalizing T_pref dec ν' with
  | nil pref _ =>
    refine ⟨ν', by simpa using PrefixExecSteps.nil pref ν', ?_⟩
    rw [← hrep.map_eq, PMF.map_comp]
    rfl
  | @cons pref o rest ν_cur _ μ_step T_step T_rest hstep _ ih =>
    let lowerS (t' : SeqOutcome Latent S.Result Store) : SeqOutcome Latent S.Result Store :=
      ⟨t'.latent, dec t'.data, t'.transcript⟩
    let decS := decodeStore M.decodeState M.decodeOut (encodeOp o) (outLen o)
    let decQ (q : StepOutcome Latent (S.Result o) Store) :
        StepOutcome Latent (S.Result o) Store := ⟨q.latent, decS q.data, q.result⟩
    have hmem {t'} (ht' : t' ∈ ν'.support) : lowerS t' ∈ ν_cur.support :=
      hrep.map_eq ▸ (PMF.mem_support_map_iff lowerS ν' _).mpr ⟨t', ht', rfl⟩
    have hlift (t') (ht' : t' ∈ ν'.support) := by
      obtain ⟨hb₁, hw₁, hinp, he₁, _⟩ := hstep (lowerS t') (hmem ht')
      dsimp only [lowerS] at hb₁ hw₁ he₁
      rw [hdec_st] at hb₁ hw₁ he₁
      have hcall := hok pref o _ ⟨rest, by simp [List.append_assoc]⟩ hb₁ hw₁ hinp ⟨_, _, he₁⟩
        ⟨ν_cur, T_pref, lowerS t', hreach, hmem ht', hdec_st t'.data⟩
      exact M.lift_op_execStore hkOp (hrep.support_inv t' ht') hb₁ hw₁ hinp
        hcall hfit₂.1 hfit₁.1
        StepOutcome.data (fun q s₂ => ⟨q.latent, s₂, q.result⟩)
        (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) he₁
    obtain ⟨t₀, ht₀⟩ := ν'.support_nonempty
    have : Nonempty (PMF (StepOutcome Latent (S.Result o) Store)) := ⟨(hlift t₀ ht₀).choose⟩
    choose! μ' hμ' using hlift
    have hrep' : RepInv (ν'.bind fun t' => (μ' t').map (t'.appendStep o))
        (ν_cur.bind fun t => (μ_step t).map (t.appendStep o))
        (fun t' => ⟨t'.latent, decS t'.data, t'.transcript⟩)
        (fun t' => M.stateInv (t'.data .state)) :=
      hrep.bind fun t' ht' _ => (hμ' t' ht').2.map fun _ _ hinv => ⟨rfl, hinv⟩
    obtain ⟨ν_final', hrest', htr⟩ := ih (hreach.snoc hstep) hfit₂.2 hfit₁.2
      (fun p o' st₁ hp => hok p o' st₁ (by
        simpa only [List.append_assoc, List.singleton_append] using hp))
      (fun _ => rfl) hrep'
    let T' (t' : SeqOutcome Latent S.Result Store) : ℝ≥0∞ :=
      (kOp : ℝ≥0∞) * T_step (lowerS t') + (M.ovOp : ℝ≥0∞)
    have htime : (∑' t', ν' t' * T' t') +
          ((kOp : ℝ≥0∞) * T_rest + ((rest.length * M.ovOp : ℕ) : ℝ≥0∞)) =
        (kOp : ℝ≥0∞) * ((∑' t, ν_cur t * T_step t) + T_rest) +
          (((o :: rest).length * M.ovOp : ℕ) : ℝ≥0∞) := by
      dsimp only [T']
      rw [tsum_mul_affine, ← tsum_map_mul ν' lowerS T_step, hrep.map_eq]
      simp only [List.length_cons, Nat.add_mul, one_mul, Nat.cast_add]
      ring
    refine ⟨ν_final', htime ▸ .cons (μ_step := μ') (T_step := T') (fun t' ht' => ?_) hrest', htr⟩
    obtain ⟨hb₁, hw₁, hinp, _, hq_all⟩ := hstep (lowerS t') (hmem ht')
    dsimp only [lowerS] at hb₁ hw₁
    rw [hdec_st] at hb₁ hw₁
    obtain ⟨hb₂, hw₂⟩ := M.state_bounded (hrep.support_inv t' ht') hb₁ hw₁
    refine ⟨hb₂, hw₂, M.mapOpIn_bounded hinp, (hμ' t' ht').1, fun q hq => ?_⟩
    have hqm := (hμ' t' ht').2.map_eq ▸ (PMF.mem_support_map_iff decQ (μ' t') _).mpr ⟨q, hq, rfl⟩
    obtain ⟨hqb, hqw, hqfr, hqdec⟩ := hq_all (decQ q) hqm
    have hqinv := (hμ' t' ht').2.support_inv q hq
    obtain ⟨hqb₂, hqw₂⟩ := M.state_bounded hqinv hqb hqw
    exact ⟨hqb₂, hqw₂, (M.state_frontier_le hqinv).trans (M.spaceMap_mono hqfr), hqdec⟩

private theorem liftObliv_init_exec
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} P₁ S w₁ sw₁)
    (M : DSSim w₁ w₂ sw₁ sw₂ C.outWidth outW₂ P₁ P₂
      C.initFrontier C.initPeak C.initOutLen C.initInput)
    (kInit : ℝ≥0∞) (hkInit : (M.cInit : ℝ≥0∞) / (1 - M.qInit) ≤ kInit)
    (hinit_fit : Fits w₂ M.initPk₂ → Fits w₁ C.initPeak)
    (hfit₂ : Fits w₂ M.initPk₂) :
    ∃ ν₀' : PMF (LatentState C.Latent Store),
      CodeExecStore w₂ P₂.initCode
        (callStore (zeroAddressSpace sw₂ M.initFr₂) M.initIn₂ outW₂ (M.outLenMap C.initOutLen))
        (threeAddressSpacePeak M.initPk₂ M.initIn₂.frontier (M.outLenMap C.initOutLen))
        (kInit * C.initTime + (M.ovInit : ℝ≥0∞)) (ν₀'.map LatentState.data) ∧
      (∀ t ∈ (ν₀'.map latentStatePort).support, M.stateInv t.data) ∧
      C.initInv ((ν₀'.map latentStatePort).map fun t => ⟨t.latent, M.decodeState t.data⟩) := by
  have hfit₁ := hinit_fit hfit₂
  obtain ⟨ν₀, he₁, hinv⟩ := C.init_exec hfit₁
  obtain ⟨ν₀', he₂, hrep⟩ := M.lift_init_execStore hkInit C.initInput_bounded hfit₂ hfit₁
    LatentState.data (fun t s₂ => ⟨t.latent, s₂⟩)
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) he₁
  refine ⟨ν₀', he₂, fun _ ht => ?_, ?_⟩
  · supp_cases ht with ⟨t, ht', rfl⟩
    exact hrep.support_inv t ht'
  · have hport : (ν₀'.map latentStatePort).map
        (fun t => (⟨t.latent, M.decodeState t.data⟩ : LatentState C.Latent _)) =
        ν₀.map latentStatePort := by
      rw [← hrep.map_eq, PMF.map_comp, PMF.map_comp]
      rfl
    exact hport ▸ hinv

private theorem liftObliv_steps_exec
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} P₁ S w₁ sw₁)
    (M : DSSim w₁ w₂ sw₁ sw₂ C.outWidth outW₂ P₁ P₂
      C.initFrontier C.initPeak C.initOutLen C.initInput)
    (kOp : ℕ) (hkOp : (M.cOp : ℝ≥0∞) / (1 - M.qOp) ≤ kOp)
    (hop_ok : ∀ ops, S.ValidOpSeq ops →
      ObliviousPeakFits w₂ (fun pref o => M.spaceMap (C.peakSpaceBound pref o)) [] ops →
      ObliviousPeakFits w₁ C.peakSpaceBound [] ops ∧
        ∀ pref o st₁, pref ++ [o] <+: ops →
          st₁.Bounded → st₁.width = sw₁ → (C.encodeOp o).Bounded →
          (∃ (T : ℝ≥0∞) (μ : PMF Store), CodeExecStore w₁ P₁.opCode
            (callStore st₁ (C.encodeOp o) C.outWidth (C.outLen o))
            (threeAddressSpacePeak (C.peakSpaceBound pref o) (C.encodeOp o).frontier
              (C.outLen o)) T μ) →
          (∃ (ν₀ : PMF (LatentState C.Latent Store))
            (ν : PMF (SeqOutcome C.Latent S.Result Store)) (T_pref : ℝ≥0∞)
            (t : SeqOutcome C.Latent S.Result Store),
            C.initInv (ν₀.map latentStatePort) ∧
            Randomized.ExecSteps P₁ S C.Latent w₁ sw₁ C.outWidth C.spaceBound C.peakSpaceBound
              C.encodeOp C.outLen C.decodeOp [] pref (ν₀.map SeqOutcome.ofLatentState) ν T_pref ∧
            t ∈ ν.support ∧ t.data .state = st₁) →
          M.opCallOk st₁ (C.encodeOp o) (C.outLen o) (C.peakSpaceBound pref o))
    (ops : List S.Op) (ν₀' : PMF (LatentState C.Latent Store))
    (hv : S.ValidOpSeq ops)
    (hfit₂ : ObliviousPeakFits w₂ (fun pref o => M.spaceMap (C.peakSpaceBound pref o)) [] ops)
    (hinv' : (∀ t ∈ (ν₀'.map latentStatePort).support, M.stateInv t.data) ∧
      C.initInv ((ν₀'.map latentStatePort).map fun t => ⟨t.latent, M.decodeState t.data⟩)) :
    ∃ (ν_final' : PMF (SeqOutcome C.Latent S.Result Store)) (T_ops' : ℝ≥0∞),
      Randomized.ExecSteps P₂ S C.Latent w₂ sw₂ outW₂
        (fun p => M.spaceMap (C.spaceBound p)) (fun p o => M.spaceMap (C.peakSpaceBound p o))
        (fun o => M.mapOpIn (C.encodeOp o) (C.outLen o)) (fun o => M.outLenMap (C.outLen o))
        (fun o out₂ => C.decodeOp o (M.decodeOut (C.outLen o) out₂))
        [] ops (ν₀'.map SeqOutcome.ofLatentState) ν_final' T_ops' ∧
      S.Contract ops (ν_final'.map SeqOutcome.transcript) ∧
      T_ops' ≤ ((kOp * C.initPotential : ℕ) : ℝ≥0∞) +
        ((ops.map fun o => kOp * C.charge o + M.ovOp).sum : ℝ≥0∞) := by
  let dec₀ (s₂ : Store) : Store :=
    threeAddressSpaceStore (M.decodeState (s₂ .state))
      (zeroAddressSpace 0 0) (zeroAddressSpace 0 0)
  let ν₀ : PMF (LatentState C.Latent Store) := ν₀'.map fun t => ⟨t.latent, dec₀ t.data⟩
  have hinv₀ : C.initInv (ν₀.map latentStatePort) := by
    have h2 := hinv'.2
    rw [PMF.map_comp] at h2 ⊢
    exact h2
  obtain ⟨hfit₁, hok⟩ := hop_ok ops hv hfit₂
  obtain ⟨ν_final, T_ops, hex, hcon, hcost⟩ := C.steps_exec ops ν₀ hv hfit₁ hinv₀
  have hrep₀ : RepInv (ν₀'.map (SeqOutcome.ofLatentState (Result := S.Result)))
      (ν₀.map SeqOutcome.ofLatentState)
      (fun t' => ⟨t'.latent, dec₀ t'.data, t'.transcript⟩)
      (fun t' => M.stateInv (t'.data .state)) :=
    ⟨by
      rw [PMF.map_comp, PMF.map_comp]
      rfl,
     forall_support_map_ofLatentState fun t ht =>
      hinv'.1 (latentStatePort t) ((PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩)⟩
  obtain ⟨ν_final', hex', htr⟩ := M.liftExecSteps hkOp hex (.nil [] _) hfit₂ hfit₁
    (fun p o st₁ hp hb hw hi he ⟨ν, Tp, t, hr, ht, hst⟩ =>
      hok p o st₁ hp hb hw hi he ⟨ν₀, ν, Tp, t, hinv₀, hr, ht, hst⟩)
    (fun _ => rfl) hrep₀
  refine ⟨ν_final', _, hex', htr ▸ hcon, ?_⟩
  rw [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate, smul_eq_mul]
  simp only [Nat.cast_add, Nat.cast_mul]
  exact (add_le_add (mul_le_mul_right hcost _) le_rfl).trans_eq (by rw [mul_add, add_assoc])

/-- Lift a `Randomized.ObliviousSequenceImpl` certificate along a `DSSim`, given upper bounds
`kInit : ℝ≥0∞` on `(M.cInit : ℝ≥0∞) / (1 - M.qInit)` and `kOp : ℕ` on
`(M.cOp : ℝ≥0∞) / (1 - M.qOp)`. Preserves `Latent` and `S.Contract`, scales `initPotential` by
`kOp`, sets `initTime := kInit * C.initTime + M.ovInit` and `charge o := kOp * C.charge o + M.ovOp`,
and sets `initInv` to require `M.stateInv` on the support together with `C.initInv` on the
`M.decodeState` pushforward. Valid for all expected times in `ℝ≥0∞`, including `⊤`. -/
@[expose] noncomputable def liftObliv
    (C : Randomized.ObliviousSequenceImpl.{u, v, z} P₁ S w₁ sw₁)
    (M : DSSim w₁ w₂ sw₁ sw₂ C.outWidth outW₂ P₁ P₂
      C.initFrontier C.initPeak C.initOutLen C.initInput)
    (kInit : ℝ≥0∞) (kOp : ℕ)
    (hkInit : (M.cInit : ℝ≥0∞) / (1 - M.qInit) ≤ kInit)
    (hkOp : (M.cOp : ℝ≥0∞) / (1 - M.qOp) ≤ kOp)
    (hinit_fit : Fits w₂ M.initPk₂ → Fits w₁ C.initPeak)
    (hop_ok : ∀ ops, S.ValidOpSeq ops →
      ObliviousPeakFits w₂ (fun pref o => M.spaceMap (C.peakSpaceBound pref o)) [] ops →
      ObliviousPeakFits w₁ C.peakSpaceBound [] ops ∧
        ∀ pref o st₁, pref ++ [o] <+: ops →
          st₁.Bounded → st₁.width = sw₁ → (C.encodeOp o).Bounded →
          (∃ (T : ℝ≥0∞) (μ : PMF (AddressSpaceStore ThreeAddressSpacePort)),
            CodeExecStore w₁ P₁.opCode
              (callStore st₁ (C.encodeOp o) C.outWidth (C.outLen o))
              (threeAddressSpacePeak (C.peakSpaceBound pref o) (C.encodeOp o).frontier
                (C.outLen o)) T μ) →
          (∃ (ν₀ : PMF (LatentState C.Latent (AddressSpaceStore ThreeAddressSpacePort)))
            (ν : PMF (SeqOutcome C.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)))
            (T_pref : ℝ≥0∞)
            (t : SeqOutcome C.Latent S.Result (AddressSpaceStore ThreeAddressSpacePort)),
            C.initInv (ν₀.map latentStatePort) ∧
            Randomized.ExecSteps P₁ S C.Latent w₁ sw₁ C.outWidth C.spaceBound C.peakSpaceBound
              C.encodeOp C.outLen C.decodeOp [] pref (ν₀.map SeqOutcome.ofLatentState) ν T_pref ∧
            t ∈ ν.support ∧ t.data .state = st₁) →
          M.opCallOk st₁ (C.encodeOp o) (C.outLen o) (C.peakSpaceBound pref o)) :
    Randomized.ObliviousSequenceImpl.{u, v, z} P₂ S w₂ sw₂ where
  Latent := C.Latent
  spaceBound p := M.spaceMap (C.spaceBound p)
  peakSpaceBound p o := M.spaceMap (C.peakSpaceBound p o)
  initFrontier := M.initFr₂
  initPeak := M.initPk₂
  initTime := kInit * C.initTime + (M.ovInit : ℝ≥0∞)
  initPotential := kOp * C.initPotential
  charge o := kOp * C.charge o + M.ovOp
  initInv ν' :=
    (∀ t ∈ ν'.support, M.stateInv t.data) ∧
    C.initInv (ν'.map fun t => ⟨t.latent, M.decodeState t.data⟩)
  outWidth := outW₂
  initInput := M.initIn₂
  initOutLen := M.outLenMap C.initOutLen
  encodeOp o := M.mapOpIn (C.encodeOp o) (C.outLen o)
  outLen o := M.outLenMap (C.outLen o)
  decodeOp o out₂ := C.decodeOp o (M.decodeOut (C.outLen o) out₂)
  initInput_bounded := M.initIn₂_bounded C.initInput_bounded
  bounded hinv t ht :=
    let ⟨hb, hw⟩ := C.bounded hinv.2 _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩)
    M.state_bounded (hinv.1 t ht) hb hw
  frontier_le hinv t ht :=
    (M.state_frontier_le (hinv.1 t ht)).trans
      (M.spaceMap_mono (C.frontier_le hinv.2 _ ((PMF.mem_support_map_iff _ _ _).mpr ⟨t, ht, rfl⟩)))
  init_exec hfit₂ := by exact M.liftObliv_init_exec C kInit hkInit hinit_fit hfit₂
  steps_exec ops ν₀' hv hfit₂ hinv' := by
    exact M.liftObliv_steps_exec C kOp hkOp hop_ok ops ν₀' hv hfit₂ hinv'

end LiftObliv

end DSSim

/-! ## Non-vacuity and computability witnesses -/

section Examples

private abbrev exSrcCode : DSCode .full .standard 1 := ⟨.skip, .skip⟩

private abbrev exTgtCode : DSCode .full .standard 1 :=
  ⟨.op (.grow 0 .state rfl), .op (.const 0 0)⟩

private def exDropOne (b : WordRAM.AddressSpace) : WordRAM.AddressSpace :=
  ⟨b.width, b.frontier - 1, fun i => b.mem (i + 1)⟩

private def exHasHeader (b : WordRAM.AddressSpace) : Prop :=
  1 ≤ b.frontier ∧ b.mem 0 = 0

private def exShiftPeak (pk : ThreeAddressSpacePort → ℕ) : ThreeAddressSpacePort → ℕ
  | .state => pk .state + 1
  | .input => pk .input
  | .output => pk .output

private def exHaltSim (p₂ : Program (ThreeAddressSpaceSig (.readWrite .full)) .standard 1)
    (hhalt : p₂[1]? = some .halt) :
    StepSim 4 4 ([.halt] : Program (ThreeAddressSpaceSig (.readWrite .full)) .standard 1) p₂ where
  Rel s₁ s₂ := s₁.pc = 0 ∧ s₂.pc = 1 ∧ exHasHeader (s₂.data.addressSpaces .state) ∧
    exDropOne (s₂.data.addressSpaces .state) = s₁.data.addressSpaces .state ∧
    s₂.data.addressSpaces .input = s₁.data.addressSpaces .input ∧
    s₂.data.addressSpaces .output = s₁.data.addressSpaces .output
  peakOk _ := True
  peakOk_anti _ _ := trivial
  peakMap := exShiftPeak
  peakMap_mono _ _ h p := by
    rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact Nat.add_le_add_right (h .state) 1
    · exact h .input
    · exact h .output
  c := 1
  c_pos := le_rfl
  q := 0
  q_lt_one := zero_lt_one
  cHalt := 1
  ExitRel fin₁ fin₂ :=
    exHasHeader (fin₂ .state) ∧ exDropOne (fin₂ .state) = fin₁ .state ∧
    fin₂ .output = fin₁ .output
  frontier_le := fun ⟨_, _, _, hst, hin, hout⟩ p => by
    rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · simp only [frontierOf, exShiftPeak, ← hst, exDropOne]
      exact Nat.sub_le_iff_le_add.mp le_rfl
    · simp [frontierOf, exShiftPeak, hin]
    · simp [frontierOf, exShiftPeak, hout]
  det_step := fun ⟨h1, _⟩ hs _ => by simp [step, h1] at hs
  rand_step := fun ⟨h1, _⟩ hpc _ _ => by simp [h1] at hpc
  halt_step := fun ⟨_, h2, hh, hst, hin, hout⟩ hs _ => by
    obtain ⟨_, rfl⟩ := step_eq_halt_iff.mp hs
    refine ⟨_, .halt (by simp [h2, hhalt]) ⟨rfl, fun p => ?_⟩, hh, hst, hout⟩
    rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · simp only [frontierOf, exShiftPeak, ← hst, exDropOne]
      exact Nat.sub_le_iff_le_add.mp le_rfl
    · simp [frontierOf, exShiftPeak, hin]
    · simp [frontierOf, exShiftPeak, hout]

private theorem exPadSim_state_bounded {st₂ : WordRAM.AddressSpace}
    (hinv : exHasHeader st₂) (hb : (exDropOne st₂).Bounded) (hw : (exDropOne st₂).width = 4) :
    st₂.Bounded ∧ st₂.width = 4 := by
  obtain ⟨h1, h0⟩ := hinv
  refine ⟨⟨fun a ha => ?_, fun a ha => ?_⟩, hw⟩
  · cases a with
    | zero =>
      rw [h0]
      exact fits_zero _
    | succ k =>
      refine hb.1 k ?_
      dsimp only [exDropOne]
      omega
  · cases a with
    | zero => omega
    | succ k =>
      refine hb.2 k ?_
      dsimp only [exDropOne]
      omega

private theorem exPadSim_init_sim :
    ∃ W : WrappedSim 4 4 exSrcCode.initProg exTgtCode.initProg
      (.init (callStore (zeroAddressSpace 4 0) (zeroAddressSpace 4 0) 4 0))
      (.init (callStore (zeroAddressSpace 4 0) (zeroAddressSpace 4 0) 4 0)),
      W.sim.c ≤ 1 ∧ W.cPre + W.sim.cHalt ≤ 1 + 1 ∧ W.sim.q ≤ 0 ∧
      W.sim.peakOk (threeAddressSpacePeak 0 (zeroAddressSpace 4 0).frontier 0) ∧
      (W.pkPre ⊔ W.sim.peakMap (threeAddressSpacePeak 0 (zeroAddressSpace 4 0).frontier 0)) ≤
        threeAddressSpacePeak 1 (zeroAddressSpace 4 0).frontier 0 ∧
      ∀ fin₁ fin₂, W.sim.ExitRel fin₁ fin₂ →
        exHasHeader (fin₂ .state) ∧ exDropOne (fin₂ .state) = fin₁ .state ∧
        fin₂ .output = fin₁ .output := by
  let st₀ := callStore (zeroAddressSpace 4 0) (zeroAddressSpace 4 0) 4 0
  let st₁ : WordRAM.AddressSpace := ⟨4, 1, Function.update (fun _ => 0) 0 0⟩
  let s₁ : State ThreeAddressSpacePort 1 :=
    ⟨1, ((Data.init (r := 1) st₀).setAddressSpace .state st₁).set 0 0⟩
  have hs : step 4 exTgtCode.initProg (.init st₀) = .next s₁ := by
    simp [step, DSCode.initProg, Code.program, Code.assemble, Cslib.Program.Code.assemble,
      Atom.toInstr, State.init, Data.init, Op.eval, st₀, st₁, s₁, callStore,
      threeAddressSpaceStore, packDSStore, zeroAddressSpace, WordRAM.AddressSpace.push?, Fits]
  let pk₂ := threeAddressSpacePeak 1 0 0
  have hdr : DetReach 4 exTgtCode.initProg pk₂ (.init st₀) s₁ 1 :=
    .step (fun p => by
        rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
          simp [frontierOf, pk₂, st₀, State.init, Data.init, callStore, threeAddressSpaceStore,
            packDSStore, zeroAddressSpace, threeAddressSpacePeak])
      hs (.refl fun p => by
        rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
          simp [frontierOf, pk₂, s₁, st₁, st₀, Data.set, Data.setAddressSpace, Data.init,
            callStore, threeAddressSpaceStore, packDSStore, zeroAddressSpace,
            threeAddressSpacePeak])
  have hdrop : exDropOne st₁ = zeroAddressSpace 4 0 :=
    WordRAM.AddressSpace.ext rfl rfl (funext fun _ => by simp [exDropOne, st₁, zeroAddressSpace])
  refine ⟨⟨exHaltSim exTgtCode.initProg rfl, 1, pk₂, s₁, 1, le_rfl, hdr,
      rfl, rfl, ⟨by simp [s₁, st₁, Data.set, Data.setAddressSpace],
        by simp [s₁, st₁, Data.set, Data.setAddressSpace]⟩,
      by simpa [s₁, Data.set, Data.setAddressSpace, State.init, Data.init, callStore,
        threeAddressSpaceStore, packDSStore] using hdrop,
      by simp [s₁, st₀, Data.set, Data.setAddressSpace, State.init, Data.init],
      by simp [s₁, st₀, Data.set, Data.setAddressSpace, State.init, Data.init]⟩,
    le_rfl, le_rfl, le_rfl, trivial, fun p => ?_, fun _ _ h => h⟩
  rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
    simp [pk₂, exHaltSim, exShiftPeak, threeAddressSpacePeak, zeroAddressSpace]

private theorem exPadSim_op_sim {st₂ inp₁ : WordRAM.AddressSpace} {outL₁ pk₁ : ℕ}
    (hinv : exHasHeader st₂) (hfr : (exDropOne st₂).frontier ≤ pk₁) :
    ∃ W : WrappedSim 4 4 exSrcCode.opProg exTgtCode.opProg
      (.init (callStore (exDropOne st₂) inp₁ 4 outL₁))
      (.init (callStore st₂ inp₁ 4 outL₁)),
      W.sim.c ≤ 1 ∧ W.cPre + W.sim.cHalt ≤ 1 + 1 ∧ W.sim.q ≤ 0 ∧
      W.sim.peakOk (threeAddressSpacePeak pk₁ inp₁.frontier outL₁) ∧
      (W.pkPre ⊔ W.sim.peakMap (threeAddressSpacePeak pk₁ inp₁.frontier outL₁)) ≤
        threeAddressSpacePeak (pk₁ + 1) inp₁.frontier outL₁ ∧
      ∀ fin₁ fin₂, W.sim.ExitRel fin₁ fin₂ →
        exHasHeader (fin₂ .state) ∧ exDropOne (fin₂ .state) = fin₁ .state ∧
        fin₂ .output = fin₁ .output := by
  let st₀ := callStore st₂ inp₁ 4 outL₁
  let s₁ : State ThreeAddressSpacePort 1 := ⟨1, (Data.init (r := 1) st₀).set 0 0⟩
  have hs : step 4 exTgtCode.opProg (.init st₀) = .next s₁ := by
    simp [step, DSCode.opProg, Code.program, Code.assemble, Cslib.Program.Code.assemble,
      Atom.toInstr, State.init, Op.eval, Data.put, s₁, Fits]
  let pk₂ := threeAddressSpacePeak (pk₁ + 1) inp₁.frontier outL₁
  have hle : frontierOf (State.init (r := 1) st₀) ≤ pk₂ := fun p => by
    rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · have h1 := hinv.1
      dsimp only [exDropOne] at hfr
      simp only [frontierOf, pk₂, st₀, State.init, Data.init, callStore, threeAddressSpaceStore,
        packDSStore, threeAddressSpacePeak]
      omega
    · exact le_rfl
    · exact le_rfl
  have hdr : DetReach 4 exTgtCode.opProg pk₂ (.init st₀) s₁ 1 :=
    .step hle hs (.refl hle)
  refine ⟨⟨exHaltSim exTgtCode.opProg rfl, 1, pk₂, s₁, 1, le_rfl, hdr,
      rfl, rfl, hinv, rfl, rfl, rfl⟩,
    le_rfl, le_rfl, le_rfl, trivial, fun p => ?_, fun _ _ h => h⟩
  rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;>
    simp [pk₂, exHaltSim, exShiftPeak, threeAddressSpacePeak]

private def exPadSim :
    DSSim 4 4 4 4 4 4 exSrcCode exTgtCode 0 0 0 (zeroAddressSpace 4 0) where
  spaceMap n := n + 1
  spaceMap_mono _ _ h := Nat.add_le_add_right h 1
  initFr₂ := 0
  initPk₂ := 1
  initIn₂ := zeroAddressSpace 4 0
  initIn₂_bounded := id
  mapOpIn inp _ := inp
  mapOpIn_bounded := id
  outLenMap := id
  decodeOut _ out := out
  stateInv := exHasHeader
  decodeState := exDropOne
  state_bounded := exPadSim_state_bounded
  state_frontier_le := fun _ => Nat.sub_le_iff_le_add.mp le_rfl
  cInit := 1
  ovInit := 1
  qInit := 0
  qInit_lt_one := zero_lt_one
  cOp := 1
  ovOp := 1
  qOp := 0
  qOp_lt_one := zero_lt_one
  opCallOk _ _ _ _ := True
  init_sim _ _ _ _ := exPadSim_init_sim
  op_sim hinv _ _ hfr _ _ _ _ := exPadSim_op_sim hinv hfr

private abbrev exSpec : StateTransitionSpec.{u, v, z} where
  State := PUnit.{u + 1}
  Op := PUnit.{v + 1}
  Result _ := PUnit.{z + 1}
  valid _ _ := True
  step _ _ _ _ := True

private def exDetCert :
    StateTransitionImpl exSrcCode
      { State := PUnit.{u + 1}, Op := PUnit.{v + 1}, Result := fun _ => PUnit.{z + 1},
        valid := fun _ _ => True, step := fun _ _ _ _ => True } 4 4 .unit where
  spaceBound _ := 0
  peakSpaceBound _ _ := 0
  initTime := 0
  charge _ _ := 0
  rep _ st := st.Bounded ∧ st.width = 4 ∧ st.frontier = 0
  initInput := zeroAddressSpace 4 0
  encodeOp _ := zeroAddressSpace 4 0
  outLen _ := 0
  decodeOp _ _ := some .unit
  initInput_bounded := bounded_zeroAddressSpace 4 0
  encodeOp_bounded _ _ := bounded_zeroAddressSpace 4 0
  bounded hr := ⟨hr.1, hr.2.1⟩
  frontier_le hr := hr.2.2.le
  init_exec _ := ⟨_, .halt rfl ⟨rfl, fun p => by rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> exact le_rfl⟩,
    ⟨bounded_zeroAddressSpace 4 0, rfl, rfl⟩, le_rfl⟩
  step_exec _ hr _ _ := ⟨_, .unit, .unit, 0, .halt rfl ⟨rfl, fun p => by
      rcases p with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
      · exact hr.2.2.le
      · exact le_rfl
      · exact le_rfl⟩, trivial, rfl, hr, le_rfl⟩

private def exLiftedDet :
    StateTransitionImpl exTgtCode
      { State := PUnit.{u + 1}, Op := PUnit.{v + 1}, Result := fun _ => PUnit.{z + 1},
        valid := fun _ _ => True, step := fun _ _ _ _ => True } 4 4 .unit :=
  exPadSim.liftDet exDetCert (fun _ => fits_zero 4) (fun _ _ _ _ _ _ => ⟨fits_zero 4, trivial⟩)

private example :
    exLiftedDet.{u, v, z}.initFrontier = 0 ∧
    exLiftedDet.{u, v, z}.initPeak = 1 ∧
    exLiftedDet.{u, v, z}.initTime = 1 ∧
    exLiftedDet.{u, v, z}.charge .unit .unit = 1 ∧
    ∃ (fin₀ : Store) (tr : exSpec.{u, v, z}.Transcript) (s_fin : PUnit.{u + 1})
      (st_fin : WordRAM.AddressSpace) (t_prog : ℕ),
      exLiftedDet.{u, v, z}.ExecProgramSteps exTgtCode.opProg .unit (fin₀ .state)
        [.unit] tr s_fin st_fin t_prog ∧
      st_fin.frontier = 1 ∧ st_fin.mem 0 = 0 ∧ t_prog ≤ 2 := by
  have hf1 : Fits 4 1 := by decide
  obtain ⟨fin₀, tr, s_fin, st_fin, t_prog, _, _, hsteps, hops, _, ⟨⟨h1, h0⟩, _, _, hf0⟩, hbd⟩ :=
    exLiftedDet.{u, v, z}.seq_program_amortized [.unit] hf1
      ⟨trivial, fun _ _ _ => trivial⟩ ⟨hf1, fun _ _ _ => trivial⟩
  refine ⟨rfl, rfl, rfl, rfl, fin₀, tr, s_fin, st_fin, t_prog, hsteps, ?_, h0, ?_⟩
  · dsimp only [exPadSim, exDropOne] at hf0
    omega
  · rcases tr with _ | ⟨⟨⟨⟩, ⟨⟩, ⟨⟩⟩, _ | _⟩
    · simp [StateTransitionSpec.Transcript.ops] at hops
    · simp only [exLiftedDet, DSSim.liftDet, exPadSim, exDetCert,
        StateTransitionSpec.totalCostTranscript] at hbd
      omega
    · simp [StateTransitionSpec.Transcript.ops] at hops

private example :
    let C' := exPadSim.liftRand exDetCert.{u, v, z}.toRandomized 1 1
      (by simp [exPadSim]) (by simp [exPadSim])
      (fun _ => fits_zero 4) (fun _ _ _ _ _ _ _ _ => ⟨fits_zero 4, fun _ _ => trivial⟩)
    C'.initTime = 1 ∧ C'.charge .unit .unit = 1 ∧
    ∃ (ν₀ : PMF (Unit × Store))
      (ν_final : PMF (CoupledState Unit PUnit.{u + 1} Store)) (T_prog C_ops : ℝ≥0∞),
      C'.ExecProgramSteps exTgtCode.opProg [.unit] (ν₀.map (CoupledState.lift .unit))
        ν_final T_prog C_ops ∧
      (∀ q ∈ ν_final.support, (q.data .state).frontier = 1 ∧ (q.data .state).mem 0 = 0) ∧
      T_prog ≤ C_ops + 1 := by
  intro C'
  have hf1 : Fits 4 1 := by decide
  obtain ⟨ν₀, ν_final, T_prog, C_ops, _, _, hex, hfin, hamort⟩ :=
    C'.seq_toExecProgramDist [.unit] hf1
      ⟨trivial, fun _ _ _ => trivial⟩ ⟨hf1, fun _ _ _ => trivial⟩
  refine ⟨by simp [C', DSSim.liftRand, exPadSim, StateTransitionImpl.toRandomized, exDetCert],
    rfl, ν₀, ν_final, T_prog, C_ops, hex, fun q hq => ?_, ?_⟩
  · obtain ⟨⟨h1, h0⟩, _, _, hf0⟩ := hfin q hq
    dsimp only [exPadSim, exDropOne] at hf0
    exact ⟨by omega, h0⟩
  · simpa [C', DSSim.liftRand, exPadSim, StateTransitionImpl.toRandomized, exDetCert] using hamort

private example :
    let C₀ := exDetCert.{u, v, z}.toRandomized.toObliviousSequenceImpl
      (fun _ => 0) (fun _ _ => 0) (fun _ => 0)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    let C' := exPadSim.liftObliv C₀ 1 1 (by simp [exPadSim]) (by simp [exPadSim])
      (fun _ => fits_zero 4)
      (fun _ _ hfit =>
        ⟨hfit.of_imp fun _ _ _ => fits_zero 4, fun _ _ _ _ _ _ _ _ _ => trivial⟩)
    C'.initTime = 1 ∧ C'.charge .unit = 1 ∧
    ∃ (ν₀ : PMF (LatentState C'.Latent Store))
      (ν_final : PMF (SeqOutcome C'.Latent exSpec.{u, v, z}.Result Store)) (T_prog : ℝ≥0∞),
      Randomized.ExecProgramSteps (exSpec.{u, v, z}.toObliviousSequenceSpec .unit)
        C'.Latent 4 4 4 C'.spaceBound C'.peakSpaceBound C'.encodeOp C'.outLen C'.decodeOp
        exTgtCode.opProg [] [.unit] (ν₀.map SeqOutcome.ofLatentState) ν_final T_prog ∧
      (∀ t ∈ ν_final.support, (t.data .state).frontier ≤ 1) ∧
      (exSpec.{u, v, z}.toObliviousSequenceSpec .unit).Contract [.unit]
        (ν_final.map SeqOutcome.transcript) ∧
      T_prog ≤ 2 := by
  intro C₀ C'
  have hf1 : Fits 4 1 := by decide
  obtain ⟨ν₀, ν_final, T_prog, _, hex, hfin, hcon, hcost⟩ :=
    C'.seq_toExecProgramDist [.unit] hf1 ⟨trivial, fun _ _ _ => trivial⟩ ⟨hf1, trivial⟩
  refine ⟨by simp [C', C₀, DSSim.liftObliv, exPadSim,
      Randomized.StateTransitionImpl.toObliviousSequenceImpl,
      StateTransitionImpl.toRandomized, exDetCert],
    rfl, ν₀, ν_final, T_prog, hex, fun t ht => (hfin t ht).2.2, hcon, ?_⟩
  simpa [C', C₀, DSSim.liftObliv, exPadSim, Randomized.ObliviousSequenceImpl.totalCharge,
    Randomized.StateTransitionImpl.toObliviousSequenceImpl,
    StateTransitionImpl.toRandomized, exDetCert, one_add_one_eq_two] using hcost

end Examples

end Cslib.DataStructure.WordRAM.AddressSpace

end
