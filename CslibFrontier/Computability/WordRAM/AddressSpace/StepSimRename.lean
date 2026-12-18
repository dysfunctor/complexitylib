/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Rename
public import CslibFrontier.Computability.WordRAM.AddressSpace.StepSim
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Injective register renaming for step-by-step address-space simulations

Transports stopping-time trees (`Cslib.WordRAM.AddressSpace.ReachTree.rename`), geometric-retry
executions (`Cslib.WordRAM.AddressSpace.GeomExec.rename`), and subprogram simulation certificates
(`Cslib.WordRAM.AddressSpace.SubprogSim.rename` and
`Cslib.WordRAM.AddressSpace.SubprogSim.rename_isSingleRand`) along an injective register map
`f : Fin r₂ → Fin r₃` and any zero-shift program embedding agreeing on all non-`halt` instructions,
building on `DetReach.rename` from `CslibFrontier.Computability.WordRAM.AddressSpace.Rename` and
framing registers outside `Set.range f`.

Tree and retry-loop lemmas follow `Rename`'s `Data.comap` and `Data.extend` convention.
`SubprogSim.rename` preserves `c`, `q`, `cExit`, `peakOk`, and `peakMap` definitionally and frames
unmapped registers against `env : Fin r₃ → ℕ` in `Rel` and `ExitRel`. All declarations are
universe-polymorphic in the address-space index types and tag/outcome types. This module is original
library infrastructure; it does not formalize a cited theorem.

## Main definitions

* `Cslib.WordRAM.AddressSpace.SubprogSim.rename`: transport a `SubprogSim` along an injective
  register map and zero-shift non-`halt` program embedding, framing unmapped registers against
  `env`.

## Main results

* `Cslib.WordRAM.AddressSpace.ReachTree.rename`: injective register renaming and non-`halt`
  embedding for `ReachTree`, preserving exit tags, exact step counts, and unmapped registers.
* `Cslib.WordRAM.AddressSpace.GeomExec.rename`: injective register renaming and non-`halt`
  embedding for `GeomExec`, preserving `c`, `q`, `pk`, and unmapped registers.
* `Cslib.WordRAM.AddressSpace.SubprogSim.rename_isSingleRand`: `SubprogSim.rename` preserves
  `StepSimCore.IsSingleRand`.
-/

public section

open scoped ENNReal
open Cslib (ProbComp)

namespace Cslib.WordRAM.AddressSpace

section Rename

variable {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis} {r₂ r₃ : ℕ}
  {f : Fin r₂ → Fin r₃} {p₂ : Program σ B r₂} {p₃ : Program σ B r₃}

/-- Lift a `ReachTree` along an injective register map `f` and a zero-shift embedding agreeing on
all non-`halt` instructions, preserving exit tags, exact step counts, and registers outside
`Set.range f`. -/
theorem ReachTree.rename [DecidableEq ι] (hf : f.Injective)
    (hp : ∀ (pc : ℕ) (i : Instr σ B r₂),
      p₂[pc]? = some i → i ≠ .halt → p₃[pc]? = some (i.rename f))
    {w pc : ℕ} {pk : ι → ℕ} {β : Type*} {x : Data ι r₃} {γ : PMF (ReachExit ι r₂ β)}
    (h : ReachTree w p₂ pk ⟨pc, x.comap f⟩ γ) :
    ReachTree w p₃ pk ⟨pc, x⟩
      (γ.map fun z => ⟨z.tag, ⟨z.state.pc, z.state.data.extend f x⟩, z.steps⟩) := by
  let liftE (z : ReachExit ι r₂ β) : ReachExit ι r₃ β :=
    ⟨z.tag, ⟨z.state.pc, z.state.data.extend f x⟩, z.steps⟩
  have hgo : ∀ {s : State ι r₂} {ν : PMF (ReachExit ι r₂ β)}, ReachTree w p₂ pk s ν →
      ReachTree w p₃ pk ⟨s.pc, s.data.extend f x⟩ (ν.map liftE) := by
    intro s ν ht
    induction ht with
    | stop b hfr =>
      rw [PMF.pure_map]
      exact .stop b hfr
    | @step s κ hfr hnext _ ih =>
      rcases stepRand_next_cases w p₂ s with hf' | ⟨fin, _, hsr⟩ | ⟨s', hst, hsr⟩ |
          ⟨dst, src, hpc, hfit⟩
      · exact absurd (hnext .fault (by simp [hf'])).choose_spec (by simp)
      · exact absurd (hnext (.halt fin) (by simp [hsr])).choose_spec (by simp)
      · have hih := ih s' (by simp [hsr])
        have hd : DetReach w p₂ pk ⟨s.pc, (s.data.extend f x).comap f⟩ s' 1 := by
          rw [Data.comap_extend hf]
          exact .step hfr hst (.refl hih.frontier_le_start)
        have hrt := hih.prepend_detReach
          (by simpa only [Data.extend_extend] using hd.rename hf hp)
        convert hrt using 1
        simp only [hsr, ProbComp.eval_pure, pmf_norm, liftE, Nat.add_comm 1]
      · have hpc₃ : p₃[s.pc]? = some (.rand (f dst) (f src)) := hp s.pc _ hpc (by simp)
        have hreg := Data.extend_regs_apply hf s.data x src
        have h1 : ReachTree w p₃ pk ⟨s.pc, s.data.extend f x⟩
            ((ProbComp.unifFin (s.data.regs src)).eval.map fun j =>
              ⟨j, ⟨s.pc + 1, (s.data.extend f x).set (f dst) j.val⟩, 1⟩) := by
          have hr := ReachTree.of_rand (s := ⟨s.pc, s.data.extend f x⟩) hfr hpc₃ (hreg.symm ▸ hfit)
          dsimp only at hr
          rwa [hreg] at hr
        have hsr₂ := eval_stepRand_rand (pc := s.pc) (x := s.data) hpc hfit
        have hrt := h1.bind
          (κ := fun z => (κ (.next ⟨s.pc + 1, s.data.set dst z.tag.val⟩)).map liftE)
          fun z hz => by
            supp_cases hz with ⟨j, _, rfl⟩
            refine (Data.extend_set hf s.data x dst j.val) ▸
              ih ⟨s.pc + 1, s.data.set dst j.val⟩ ?_
            simp only [hsr₂, supp_norm]
            exact ⟨j, rfl⟩
        convert hrt using 1
        simp only [hsr₂, pmf_norm, liftE, Nat.add_comm 1]
  simpa only [Data.extend_comap, liftE] using hgo h

/-- Lift a `GeomExec` retry loop along an injective register map `f` and a zero-shift embedding
agreeing on all non-`halt` instructions, preserving `c`, `q`, `pk`, and registers outside
`Set.range f`. -/
theorem GeomExec.rename [DecidableEq ι] (hf : f.Injective)
    (hp : ∀ (pc : ℕ) (i : Instr σ B r₂),
      p₂[pc]? = some i → i ≠ .halt → p₃[pc]? = some (i.rename f))
    {w pc c : ℕ} {pk : ι → ℕ} {q : ℝ≥0∞} {α : Type*} {μ : PMF α}
    {x : Data ι r₃} {post : α → State ι r₂ → Prop}
    (h : GeomExec w p₂ ⟨pc, x.comap f⟩ pk c q μ post) :
    GeomExec w p₃ ⟨pc, x⟩ pk c q μ
      (fun a s₃' => ∃ s₂', post a s₂' ∧ s₃' = ⟨s₂'.pc, s₂'.data.extend f x⟩) := by
  obtain ⟨I, hs, hround⟩ := h
  refine ⟨fun u₃ => ∃ u₂, I u₂ ∧ u₃ = ⟨u₂.pc, u₂.data.extend f x⟩,
    ⟨⟨pc, x.comap f⟩, hs, by simp [Data.extend_comap]⟩, ?_⟩
  rintro _ ⟨u₂, hu₂, rfl⟩
  obtain ⟨q_u, γ, hqu, hrt, hsupp, hnone, hsome⟩ := hround u₂ hu₂
  have hrt₃ := (show ReachTree w p₂ pk ⟨u₂.pc, (u₂.data.extend f x).comap f⟩ γ by
    rwa [Data.comap_extend hf]).rename hf hp
  simp only [Data.extend_extend] at hrt₃
  have htag : (γ.map fun z =>
      (⟨z.tag, ⟨z.state.pc, z.state.data.extend f x⟩, z.steps⟩ :
        ReachExit ι r₃ (Option α))).map ReachExit.tag = γ.map ReachExit.tag := by
    rw [PMF.map_comp]
    rfl
  refine ⟨q_u, _, hqu, hrt₃, fun z hz => ?_, htag ▸ hnone, fun a => htag ▸ hsome a⟩
  supp_cases hz with ⟨y, hy, rfl⟩
  obtain ⟨h1, h2, h3⟩ := hsupp y hy
  refine ⟨h1, h2, ?_⟩
  cases ht : y.tag <;> exact ⟨y.state, by simpa [ht] using h3, rfl⟩

end Rename

section SubprogRename

variable {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
  {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis}
  {r₁ r₂ r₃ w₁ w₂ exitPc : ℕ}
  {p₁ : Program σ₁ B₁ r₁} {p₂ : Program σ₂ B₂ r₂} {p₃ : Program σ₂ B₂ r₃}
  {f : Fin r₂ → Fin r₃}

/-- Transport a `SubprogSim` along an injective register map `f : Fin r₂ → Fin r₃` and a zero-shift
embedding agreeing on all non-`halt` instructions, framing registers outside `Set.range f` against
`env`. Preserves `c`, `q`, `cExit`, `peakOk`, and `peakMap` definitionally. -/
@[expose] def SubprogSim.rename (S : SubprogSim w₁ w₂ p₁ p₂ exitPc) (hf : f.Injective)
    (hp : ∀ (pc : ℕ) (i : Instr σ₂ B₂ r₂),
      p₂[pc]? = some i → i ≠ .halt → p₃[pc]? = some (i.rename f))
    (env : Fin r₃ → ℕ) : SubprogSim w₁ w₂ p₁ p₃ exitPc :=
  { S with
    Rel s₁ s₃ := S.Rel s₁ ⟨s₃.pc, s₃.data.comap f⟩ ∧
      ∀ j, j ∉ Set.range f → s₃.data.regs j = env j
    frontier_le := fun h => S.frontier_le h.1
    det_step := fun ⟨hrel, henv⟩ hs hok => by
      obtain ⟨s₂', k, hk1, hk2, hdr, hrel'⟩ := S.det_step hrel hs hok
      exact ⟨⟨s₂'.pc, s₂'.data.extend f _⟩, k, hk1, hk2, hdr.rename hf hp,
        by simpa only [Data.comap_extend hf] using hrel',
        fun j hj => (Data.extend_regs_of_notMem _ _ hj).trans (henv j hj)⟩
    rand_step := fun ⟨hrel, henv⟩ hpc hfit hok => by
      refine ((S.rand_step hrel hpc hfit hok).rename hf hp).mono le_rfl le_rfl ?_
      rintro _ _ ⟨s₂', hr, rfl⟩
      exact ⟨by simpa only [Data.comap_extend hf] using hr,
        fun j hj => (Data.extend_regs_of_notMem _ _ hj).trans (henv j hj)⟩
    ExitRel y₁ y₃ := S.ExitRel y₁ (y₃.comap f) ∧ ∀ j, j ∉ Set.range f → y₃.regs j = env j
    exit_step := fun ⟨hrel, henv⟩ hs hok => by
      obtain ⟨y₂, k, hk, hdr, hex⟩ := S.exit_step hrel hs hok
      exact ⟨y₂.extend f _, k, hk, hdr.rename hf hp,
        by simpa only [Data.comap_extend hf] using hex,
        fun j hj => (Data.extend_regs_of_notMem _ _ hj).trans (henv j hj)⟩ }

/-- `SubprogSim.rename` preserves `StepSimCore.IsSingleRand`. -/
theorem SubprogSim.rename_isSingleRand (S : SubprogSim w₁ w₂ p₁ p₂ exitPc) (hf : f.Injective)
    (hp : ∀ (pc : ℕ) (i : Instr σ₂ B₂ r₂),
      p₂[pc]? = some i → i ≠ .halt → p₃[pc]? = some (i.rename f))
    (env : Fin r₃ → ℕ) (h : S.IsSingleRand) :
    (S.rename hf hp env).IsSingleRand := by
  rintro s₁ s₃ dst src ⟨hrel, henv⟩ hpc hfit hok
  obtain ⟨s₂a, ka, dst', src', hpre, hpc', hb, hfit', hpost⟩ := h hrel hpc hfit hok
  have hreg := Data.extend_regs_apply hf s₂a.data s₃.data src'
  refine ⟨⟨s₂a.pc, s₂a.data.extend f s₃.data⟩, ka, f dst', f src', hpre.rename hf hp,
    hp s₂a.pc _ hpc' (by simp), hreg.trans hb, hreg.symm ▸ hfit', fun j => ?_⟩
  obtain ⟨s₂', kb, hkb, hdr, hrel'⟩ := hpost j
  have hset : ((s₂a.data.extend f s₃.data).set (f dst') j.val).comap f =
      s₂a.data.set dst' j.val := by
    rw [← Data.extend_set hf, Data.comap_extend hf]
  have hdr₃ := (show DetReach w₂ p₂ _
      ⟨s₂a.pc + 1, ((s₂a.data.extend f s₃.data).set (f dst') j.val).comap f⟩ s₂' kb from
    hset ▸ hdr).rename hf hp
  rw [← Data.extend_set hf, Data.extend_extend, Data.extend_set hf] at hdr₃
  exact ⟨⟨s₂'.pc, s₂'.data.extend f s₃.data⟩, kb, hkb, hdr₃,
    by simpa only [Data.comap_extend hf] using hrel',
    fun m hm => (Data.extend_regs_of_notMem _ _ hm).trans (henv m hm)⟩

end SubprogRename

/-! ## Non-vacuity witness -/

section Examples

private example :
    let σ : AddressSpaceSig Unit := fun _ => .readWrite .full
    let st : AddressSpaceStore Unit := fun _ => AddressSpace.empty 4
    let code : Code σ Basis.standard 1 := .rand 0 0
    let f : Fin 1 → Fin 2 := Fin.castAdd 1
    let p₃ : Program σ Basis.standard 2 :=
      [.jump 2, .jump 2] ++ (code.rename f).assemble 2 ++ [.halt]
    ∃ S₃ : SubprogSim 4 4 code.program p₃ (2 + code.size),
      S₃.IsSingleRand ∧ S₃.Rel (.init st) ⟨2, ⟨![0, 7], st⟩⟩ := by
  intro σ st code f p₃
  obtain ⟨hpad, hemb⟩ := embed_replicate_halt_assemble (p₃ := p₃)
    ⟨[.jump 2, .jump 2], [.halt], rfl, rfl⟩
  have hprog : code.program = [.rand 0 0, .halt] := rfl
  let S₂ : SubprogSim 4 4 code.program (List.replicate 2 .halt ++ code.assemble 2)
      (2 + code.size) :=
    { Rel s₁ s₂ := s₂ = ⟨2 + s₁.pc, s₁.data⟩ ∧ s₁.pc ≤ 1
      peakOk := fun _ => True, peakOk_anti := fun _ _ => trivial
      peakMap := id, peakMap_mono := monotone_id
      c := 1, c_pos := le_rfl, q := 0, q_lt_one := zero_lt_one
      frontier_le := by
        rintro ⟨_, _⟩ _ ⟨rfl, _⟩
        exact le_rfl
      det_step := by
        rintro ⟨_ | _ | _, _⟩ _ _ ⟨rfl, hle⟩ hs _
        · simp [hprog, step] at hs
        · simp [hprog, step] at hs
        · simp at hle
      rand_step := by
        rintro ⟨_ | _ | _, x⟩ _ dst src ⟨rfl, hle⟩ hpc hfit _
        · obtain ⟨rfl, rfl⟩ := by simpa [hprog] using hpc
          exact GeomExec.of_singleRand (.refl le_rfl) hpad.head rfl hfit fun j =>
            ⟨⟨3, x.set 0 j.val⟩, 0, le_rfl, .refl le_rfl, rfl, le_rfl⟩
        · simp [hprog] at hpc
        · simp at hle
      cExit := 0, ExitRel := Eq
      exit_step := by
        rintro ⟨_ | _ | _, x⟩ _ _ ⟨rfl, hle⟩ hs _
        · obtain ⟨hpc, _⟩ := step_eq_halt_iff.mp hs
          simp [hprog] at hpc
        · exact ⟨x, 0, le_rfl, .refl le_rfl, rfl⟩
        · simp at hle }
  have hsr : S₂.IsSingleRand := by
    rintro ⟨_ | _ | _, x⟩ _ dst src ⟨rfl, hle⟩ hpc hfit _
    · obtain ⟨rfl, rfl⟩ := by simpa [hprog] using hpc
      exact ⟨⟨2, x⟩, 0, 0, 0, .refl le_rfl, hpad.head, rfl, hfit, fun j =>
        ⟨⟨3, x.set 0 j.val⟩, 0, le_rfl, .refl le_rfl, rfl, le_rfl⟩⟩
    · simp [hprog] at hpc
    · simp at hle
  have hcomap : (⟨![0, 7], st⟩ : Data Unit 2).comap f = Data.init st :=
    Data.ext (funext fun i => Fin.eq_zero i ▸ rfl) rfl
  exact ⟨S₂.rename (Fin.castAdd_injective 1 1) hemb ![0, 7], S₂.rename_isSingleRand _ _ _ hsr,
    ⟨congrArg (State.mk 2) hcomap, Nat.zero_le 1⟩, fun _ _ => rfl⟩

end Examples

end Cslib.WordRAM.AddressSpace

end
