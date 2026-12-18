/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.StepSim

/-!
# Macro-lowering bridges for address-space simulations

This module connects structured and flat `Cslib.WordRAM.AddressSpace` macro-lowering passes to the
`(c, q)` step-by-step simulation framework of
`CslibFrontier.Computability.WordRAM.AddressSpace.StepSim`.

`CodeMacro` bundles per-operation and per-`rand` structured gadgets with a `CondLowering` (`direct`
for single-instruction test translation, `gadget` for `pre`/`test`/`post` condition evaluation and
cleanup). It lowers both structured `Code` (`CodeMacro.compileCode`) and flat `Program`s
(`CodeMacro.compileProg`, redirecting `Instr.halt` to an explicit `exitPc` and mapping out-of-range
jump targets to the end of the lowered block). Given a `CodeMacro.Sound` certificate,
`CodeMacro.Sound.toSubprogSim` (requiring `randOk` only when `code.ops` contains `Atom.rand`),
`CodeMacro.Sound.toSubprogSimDet` (for deterministic halting runs even when `randOk` is `False` and
dead `Atom.rand` nodes appear in untaken branches), and `CodeMacro.Sound.toSubprogSimProg`
(requiring `randOk` only when `p₁` contains `Instr.rand`, and `ProgBranchOk` only when `p₁` contains
`Instr.branch`) produce `SubprogSim` certificates directly. Entry pairs for the abstract relation
`CodeMacro.Sound.BlockRel` are introduced by `CodeMacro.Sound.blockRel_entry` (from
`S.dataRel x₁ x₂` alone); `CodeMacro.SingleRand` supplies both strict (`q = 0`) `rand_sound` proofs
and `StepSimCore.IsSingleRand` witnesses.

All declarations are universe-polymorphic in the address-space index types. This module is original
library infrastructure; it does not formalize a cited theorem.

## Main definitions

* `Cslib.WordRAM.AddressSpace.CondLowering`, `Cslib.WordRAM.AddressSpace.CodeMacro`: condition
  lowering mode (`direct` or `gadget`) and structured/flat macro specification.
* `Cslib.WordRAM.AddressSpace.CodeMacro.compileCode`,
  `Cslib.WordRAM.AddressSpace.CodeMacro.instrWidth`,
  `Cslib.WordRAM.AddressSpace.CodeMacro.offsetAt`,
  `Cslib.WordRAM.AddressSpace.CodeMacro.compileProg`: structured and flat macro lowering and
  cumulative instruction-slot offsets.
* `Cslib.WordRAM.AddressSpace.CondLowering.Sound`,
  `Cslib.WordRAM.AddressSpace.CondLowering.Sound.ProgBranchOk`,
  `Cslib.WordRAM.AddressSpace.CodeMacro.Sound`,
  `Cslib.WordRAM.AddressSpace.CodeMacro.SingleRand`: per-gadget soundness certificates, flat-branch
  slack predicate, and single-`rand` lowering predicate.
* `Cslib.WordRAM.AddressSpace.CodeMacro.Sound.BlockRel`: abstract simulation relation backing
  `toSubprogSim` and `toSubprogSimDet`.
* `Cslib.WordRAM.AddressSpace.CodeMacro.Sound.toSubprogSim`,
  `Cslib.WordRAM.AddressSpace.CodeMacro.Sound.toSubprogSimDet`,
  `Cslib.WordRAM.AddressSpace.CodeMacro.Sound.toSubprogSimProg`: `SubprogSim` constructors for
  structured, deterministically halting structured, and flat macro-lowered programs.

## Main results

* `Cslib.WordRAM.AddressSpace.CodeMacro.compileCode_map`,
  `Cslib.WordRAM.AddressSpace.CodeMacro.compileCode_not_readsWidth`,
  `Cslib.WordRAM.AddressSpace.CodeMacro.length_compileProg`: atom-map fusion, CPU word-width
  independence preservation, and exact lowered flat-program length.
* `Cslib.WordRAM.AddressSpace.CodeMacro.SingleRand.geomExec`,
  `Cslib.WordRAM.AddressSpace.CodeMacro.Sound.toSubprogSim_isSingleRand`,
  `Cslib.WordRAM.AddressSpace.CodeMacro.Sound.toSubprogSimProg_isSingleRand`: strict `GeomExec`
  discharge and `StepSimCore.IsSingleRand` lifting for structured and flat macro simulations.
* `Cslib.WordRAM.AddressSpace.CodeMacro.Sound.compileCode_detReach`: deterministic
  `CodeExecPeak`-to-`DetReach` transfer through `toSubprogSimDet` without requiring `randOk`.
-/

public section

open scoped ENNReal
open Cslib (ProbComp)
open Cslib.Program (Contains)

namespace Cslib.WordRAM.AddressSpace

section TraceHelpers

variable {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}

private theorem detReach_of_exec_le {w pc T : ℕ} {c : Code σ B r} {x : Data ι r}
    {Q : Data ι r → Prop} {pkB : ι → ℕ} {p : Program σ B r}
    (h : CodeExecPeak w c x (fun y pk => Q y ∧ pk ≤ pkB) T)
    (hp : Contains p pc (c.assemble pc)) :
    ∃ y k, k ≤ T ∧ (0 < c.size → 1 ≤ k) ∧ Q y ∧
      DetReach w p pkB ⟨pc, x⟩ ⟨pc + c.size, y⟩ k :=
  let ⟨y, _, k, hk, hpos, ⟨hQ, hpk⟩, hdr⟩ := DetReach.of_codeExecPeak h hp
  ⟨y, k, hk, hpos, hQ, hdr.mono_peak hpk⟩

private theorem detReach_single {w : ℕ} {p : Program σ B r} {pk : ι → ℕ} {s s' : State ι r}
    (hfr : frontierOf s ≤ pk) (hs : step w p s = .next s') (hfr' : frontierOf s' ≤ pk) :
    DetReach w p pk s s' 1 :=
  .step hfr hs (.refl hfr')

private theorem detReach_jump {w pc tgt : ℕ} {p : Program σ B r} {pk : ι → ℕ} {x : Data ι r}
    (hfr : (fun t => (x.addressSpaces t).frontier) ≤ pk) (hj : p[pc]? = some (.jump tgt)) :
    DetReach w p pk ⟨pc, x⟩ ⟨tgt, x⟩ 1 :=
  .step hfr (by simp [step, hj]) (.refl hfr)

end TraceHelpers

private theorem frontierOf_sup_mk {ι : Type*} {r : ℕ} (s : State ι r) (pc : ℕ) :
    frontierOf s ⊔ frontierOf (⟨pc, s.data⟩ : State ι r) = frontierOf s :=
  sup_idem _

/-! ## Condition lowering and `CodeMacro` -/

universe u₁ u₂

/-- Strategy for lowering source register conditions `Cond r₁` into target code. -/
inductive CondLowering {ι₂ : Type u₂} (σ₂ : AddressSpaceSig ι₂) (B₂ : Basis) (r₁ r₂ : ℕ) where
  /-- Translate each condition directly to a single target condition with no setup or cleanup. -/
  | direct (test : Cond r₁ → Cond r₂)
  /-- Evaluate `pre cd` before testing `test cd`, then restore the state relation with `post`. -/
  | gadget (pre : Cond r₁ → Code σ₂ B₂ r₂) (test : Cond r₁ → Cond r₂) (post : Code σ₂ B₂ r₂)

/-- Macro lowering specification translating source data operations, random draws, and register
conditions into target structured `Code` and conditions. -/
structure CodeMacro {ι₁ : Type u₁} {ι₂ : Type u₂}
    (σ₁ : AddressSpaceSig ι₁) (B₁ : Basis) (r₁ : ℕ)
    (σ₂ : AddressSpaceSig ι₂) (B₂ : Basis) (r₂ : ℕ) where
  /-- Structured gadget implementing each flat data operation `Op`. -/
  fOp : Op σ₁ B₁ r₁ → Code σ₂ B₂ r₂
  /-- Structured gadget implementing `rand dst src`. -/
  fRand : Fin r₁ → Fin r₁ → Code σ₂ B₂ r₂
  /-- Lowering strategy for branch and loop conditions. -/
  fCond : CondLowering σ₂ B₂ r₁ r₂

namespace CodeMacro

section Syntax

variable {ι₁ : Type u₁} {ι₂ : Type u₂}
  {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ : ℕ}

/-- Lower a structured address-space program `Code` under macro `M`. Under `CondLowering.gadget`,
each branch runs `pre cd` before testing and `post` on entry to either arm; each loop runs `pre cd`
before entry, wraps the body as `.seq post (.seq body' (pre cd))`, and runs `post` on exit. -/
@[expose] def compileCode (M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂) :
    Code σ₁ B₁ r₁ → Code σ₂ B₂ r₂
  | .skip => .skip
  | .op o => M.fOp o
  | .rand dst src => M.fRand dst src
  | .seq c₁ c₂ => .seq (M.compileCode c₁) (M.compileCode c₂)
  | .branch cd pos neg =>
    match M.fCond with
    | .direct test => .branch (test cd) (M.compileCode pos) (M.compileCode neg)
    | .gadget pre test post =>
      .seq (pre cd) (.branch (test cd) (.seq post (M.compileCode pos))
        (.seq post (M.compileCode neg)))
  | .loop cd body =>
    match M.fCond with
    | .direct test => .loop (test cd) (M.compileCode body)
    | .gadget pre test post =>
      .seq (pre cd) (.seq (.loop (test cd) (.seq post (.seq (M.compileCode body) (pre cd)))) post)
  | .loopUntil cd body =>
    match M.fCond with
    | .direct test => .loopUntil (test cd) (M.compileCode body)
    | .gadget pre test post =>
      .seq (pre cd)
        (.seq (.loopUntil (test cd) (.seq post (.seq (M.compileCode body) (pre cd)))) post)

/-- Fuse an atom-level `Cslib.Program.Code.map` (keeping conditions unchanged) into
`CodeMacro.compileCode`. -/
theorem compileCode_map {ι₀ : Type*} {σ₀ : AddressSpaceSig ι₀} {B₀ : Basis}
    {M₁ : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂} {M₀ : CodeMacro σ₀ B₀ r₁ σ₂ B₂ r₂}
    {fAtom : Atom σ₀ B₀ r₁ → Atom σ₁ B₁ r₁}
    (hOp : ∀ o, ∃ o', fAtom (.op o) = .op o' ∧ M₁.fOp o' = M₀.fOp o)
    (hRand : ∀ d s, ∃ d' s', fAtom (.rand d s) = .rand d' s' ∧ M₁.fRand d' s' = M₀.fRand d s)
    (hCond : M₁.fCond = M₀.fCond) (c : Code σ₀ B₀ r₁) :
    M₁.compileCode (c.map fAtom id) = M₀.compileCode c := by
  induction c with
  | skip => rfl
  | op a =>
    cases a with
    | op o =>
      obtain ⟨o', ha, hf⟩ := hOp o
      simp only [Cslib.Program.Code.map, ha, compileCode, hf]
    | rand d s =>
      obtain ⟨d', s', ha, hf⟩ := hRand d s
      simp only [Cslib.Program.Code.map, ha, compileCode, hf]
  | seq _ _ ih₁ ih₂ => exact congrArg₂ Code.seq ih₁ ih₂
  | branch _ _ _ ih₁ ih₂ =>
    simp only [Cslib.Program.Code.map, id_eq, compileCode, hCond, ih₁, ih₂]
  | loop _ _ ih | loopUntil _ _ ih =>
    simp only [Cslib.Program.Code.map, id_eq, compileCode, hCond, ih]

/-- `CodeMacro.compileCode` preserves `¬ReadsWidth` whenever `fOp` preserves it on data operations
and `fRand` and any condition gadgets do not read the CPU word width. -/
theorem compileCode_not_readsWidth {M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂} {c : Code σ₁ B₁ r₁}
    (hOp : ∀ o, ¬o.ReadsWidth → ¬(M.fOp o).ReadsWidth)
    (hRand : ∀ d s, ¬(M.fRand d s).ReadsWidth)
    (hCond : match M.fCond with
      | .direct _ => True
      | .gadget pre _ post => (∀ cd, ¬(pre cd).ReadsWidth) ∧ ¬post.ReadsWidth)
    (hc : ¬c.ReadsWidth) : ¬(M.compileCode c).ReadsWidth := by
  induction c with
  | skip => simp [compileCode]
  | op a =>
    cases a with
    | op o => exact hOp o (by simpa [Code.op] using hc)
    | rand d s => exact hRand d s
  | seq _ _ ih₁ ih₂ =>
    rw [show Cslib.Program.Code.seq _ _ = Code.seq _ _ from rfl,
      Code.readsWidth_seq, not_or] at hc
    simpa [compileCode] using ⟨ih₁ hc.1, ih₂ hc.2⟩
  | branch cd _ _ ih₁ ih₂ =>
    rw [show Cslib.Program.Code.branch _ _ _ = Code.branch _ _ _ from rfl,
      Code.readsWidth_branch, not_or] at hc
    cases hfc : M.fCond with
    | direct _ => simpa [compileCode, hfc] using ⟨ih₁ hc.1, ih₂ hc.2⟩
    | gadget _ _ _ =>
      simp only [hfc] at hCond
      simp [compileCode, hfc, hCond.1 cd, hCond.2, ih₁ hc.1, ih₂ hc.2]
  | loop cd _ ih | loopUntil cd _ ih =>
    cases hfc : M.fCond with
    | direct _ => simpa [compileCode, hfc] using ih hc
    | gadget _ _ _ =>
      simp only [hfc] at hCond
      simp [compileCode, hfc, hCond.1 cd, hCond.2, ih hc]

/-- Number of flat target instructions emitted by `CodeMacro.compileProg` for a single source
instruction. -/
@[expose] def instrWidth (M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂) : Instr σ₁ B₁ r₁ → ℕ
  | .op o => (M.fOp o).size
  | .rand dst src => (M.fRand dst src).size
  | .branch cd _ =>
    match M.fCond with
    | .direct _ => 1
    | .gadget pre _ post => (pre cd).size + 2 * post.size + 3
  | .jump _ | .halt => 1

/-- Cumulative target-instruction offset of source index `k` inside `M.compileProg`. For
`k ≥ p₁.length`, this equals `(p₁.map M.instrWidth).sum`, the offset immediately past the lowered
block. -/
@[expose] def offsetAt (M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂)
    (p₁ : Program σ₁ B₁ r₁) (k : ℕ) : ℕ :=
  ((p₁.map M.instrWidth).take k).sum

private theorem offsetAt_succ (M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂)
    {p₁ : Program σ₁ B₁ r₁} {k : ℕ} {i : Instr σ₁ B₁ r₁} (hk : p₁[k]? = some i) :
    M.offsetAt p₁ (k + 1) = M.offsetAt p₁ k + M.instrWidth i := by
  simp [offsetAt, List.take_add_one, hk]

private abbrev emitInstr (M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂)
    (pcMap : ℕ → ℕ) (exitPc slotPc : ℕ) : Instr σ₁ B₁ r₁ → Program σ₂ B₂ r₂
  | .op o => (M.fOp o).assemble slotPc
  | .rand dst src => (M.fRand dst src).assemble slotPc
  | .jump tgt => [.jump (pcMap tgt)]
  | .halt => [.jump exitPc]
  | .branch cd tgt =>
    match M.fCond with
    | .direct test => [.branch (test cd) (pcMap tgt)]
    | .gadget pre test post =>
      let brPc := slotPc + (pre cd).size
      let takenPc := brPc + 1 + post.size + 1
      (pre cd).assemble slotPc ++ .branch (test cd) takenPc ::
        (post.assemble (brPc + 1) ++ .jump (takenPc + post.size + 1) ::
          (post.assemble takenPc ++ [.jump (pcMap tgt)]))

/-- Lower a flat program `p₁` for placement at `basePc`, redirecting every `Instr.halt` to
`Instr.jump exitPc` and relocating every jump/branch target `tgt` to
`basePc + M.offsetAt p₁ tgt` (which lands immediately past the lowered block when
`tgt ≥ p₁.length`). Under `CondLowering.gadget`, `branch cd tgt` emits `pre cd`, a conditional
branch, `post` plus a jump to the next slot, and `post` plus a jump to the relocated `tgt`. -/
def compileProg (M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂)
    (basePc exitPc : ℕ) (p₁ : Program σ₁ B₁ r₁) : Program σ₂ B₂ r₂ :=
  p₁.foldr (fun i acc curPc =>
    M.emitInstr (fun k => basePc + M.offsetAt p₁ k) exitPc curPc i ++
      acc (curPc + M.instrWidth i)) (fun _ => []) basePc

private theorem length_emitInstr (M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂)
    (pcMap : ℕ → ℕ) (exitPc slotPc : ℕ) (i : Instr σ₁ B₁ r₁) :
    (M.emitInstr pcMap exitPc slotPc i).length = M.instrWidth i := by
  cases i with
  | op _ | rand _ _ | jump _ | halt =>
    dsimp only [emitInstr]
    simp [instrWidth]
  | branch cd _ =>
    dsimp only [emitInstr]
    cases hfc : M.fCond with
    | direct _ => simp [instrWidth, hfc]
    | gadget _ _ _ =>
      simp only [instrWidth, hfc, List.length_append, List.length_cons,
        List.length_nil, Code.length_assemble]
      omega

/-- Exact instruction count of `CodeMacro.compileProg`, independent of `basePc` and `exitPc`. -/
theorem length_compileProg (M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂)
    (basePc exitPc : ℕ) (p₁ : Program σ₁ B₁ r₁) :
    (M.compileProg basePc exitPc p₁).length = (p₁.map M.instrWidth).sum := by
  have hgo (pcMap : ℕ → ℕ) (l : Program σ₁ B₁ r₁) (curPc : ℕ) :
      (l.foldr (fun i acc pc => M.emitInstr pcMap exitPc pc i ++ acc (pc + M.instrWidth i))
        (fun _ => []) curPc).length = (l.map M.instrWidth).sum := by
    induction l generalizing curPc with
    | nil => rfl
    | cons _ _ ih => simp [length_emitInstr, ih]
  exact hgo _ p₁ basePc

private theorem contains_compileProg_slot (M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂)
    {basePc exitPc k : ℕ} {p₁ : Program σ₁ B₁ r₁} {p₂ : Program σ₂ B₂ r₂} {i : Instr σ₁ B₁ r₁}
    (hp₂ : Contains p₂ basePc (M.compileProg basePc exitPc p₁)) (hk : p₁[k]? = some i) :
    Contains p₂ (basePc + M.offsetAt p₁ k)
      (M.emitInstr (fun j => basePc + M.offsetAt p₁ j) exitPc
        (basePc + M.offsetAt p₁ k) i) := by
  have hgo (pcMap : ℕ → ℕ) : ∀ (l : Program σ₁ B₁ r₁) (n curPc : ℕ), l[n]? = some i →
      Contains (l.foldr (fun x acc pc => M.emitInstr pcMap exitPc pc x ++ acc (pc + M.instrWidth x))
          (fun _ => []) curPc)
        (M.offsetAt l n) (M.emitInstr pcMap exitPc (curPc + M.offsetAt l n) i) := by
    intro l
    induction l with
    | nil =>
      intro _ _ h
      cases h
    | cons hd tl ih =>
      rintro (_ | n) curPc h
      · cases h
        exact ⟨[], _, rfl, rfl⟩
      · obtain ⟨pre, post, hsplit, hpre⟩ := ih n (curPc + M.instrWidth hd) h
        refine ⟨M.emitInstr pcMap exitPc curPc hd ++ pre, post, ?_,
          by simp [length_emitInstr, hpre, offsetAt]⟩
        simp only [List.foldr_cons, hsplit, List.append_assoc, offsetAt, List.map_cons,
          List.take_succ_cons, List.sum_cons, Nat.add_assoc]
  obtain ⟨pre₁, post₁, rfl, hlen₁⟩ := hp₂
  obtain ⟨pre₂, post₂, hsplit, hlen₂⟩ := hgo (fun j => basePc + M.offsetAt p₁ j) p₁ k basePc hk
  refine ⟨pre₁ ++ pre₂, post₂ ++ post₁, ?_, by simp [hlen₁, hlen₂]⟩
  change pre₁ ++ p₁.foldr _ (fun _ => []) basePc ++ post₁ = _
  rw [hsplit]
  simp only [List.append_assoc]

end Syntax

end CodeMacro

/-! ## Soundness certificates and `SingleRand` -/

/-- Soundness certificate for a `CondLowering` with respect to `dataRel`, `peakOk`, `peakMap`, and
per-step budget `c`. Lives in `Type (max u₁ u₂)` so `gadget` exposes its intermediate relation
`condRel` and step bounds `tPre`, `tPost` directly. -/
inductive CondLowering.Sound {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₂]
    {σ₂ : AddressSpaceSig ι₂} {B₂ : Basis} {r₁ r₂ : ℕ}
    (w₂ : ℕ) (dataRel : Data ι₁ r₁ → Data ι₂ r₂ → Prop)
    (peakOk : (ι₁ → ℕ) → Prop) (peakMap : (ι₁ → ℕ) → (ι₂ → ℕ)) (c : ℕ) :
    CondLowering σ₂ B₂ r₁ r₂ → Type (max u₁ u₂) where
  /-- Direct condition lowering preserves truth values on `dataRel`-related states. -/
  | direct {test : Cond r₁ → Cond r₂}
      (cond_iff : ∀ {cd x₁ x₂}, dataRel x₁ x₂ →
        ((test cd).Holds ⟨x₂.regs, fun _ => 0⟩ ↔ cd.Holds ⟨x₁.regs, fun _ => 0⟩)) :
      Sound w₂ dataRel peakOk peakMap c (.direct test)
  /-- Gadget condition lowering moves from `dataRel` to `condRel cd` in at most `tPre` steps,
  agrees with `cd` on `condRel cd`, and returns to `dataRel` in at most `tPost` steps, with
  `tPre + 1 + tPost ≤ c`. Neither `pre cd` nor `post` needs positive size because the control-flow
  instruction itself supplies at least one step, and the mapped frontier bound on intermediate
  `condRel` states is derived from `pre_sound` via `CodeExecPeak.frontier_le`. -/
  | gadget {pre : Cond r₁ → Code σ₂ B₂ r₂} {test : Cond r₁ → Cond r₂} {post : Code σ₂ B₂ r₂}
      (condRel : Cond r₁ → Data ι₁ r₁ → Data ι₂ r₂ → Prop) (tPre tPost : ℕ)
      (steps_le : tPre + 1 + tPost ≤ c)
      (pre_sound : ∀ {cd x₁ x₂}, dataRel x₁ x₂ → peakOk (fun t => (x₁.addressSpaces t).frontier) →
        CodeExecPeak w₂ (pre cd) x₂
          (fun y₂ pk => condRel cd x₁ y₂ ∧ pk ≤ peakMap (fun t => (x₁.addressSpaces t).frontier))
          tPre)
      (cond_iff : ∀ {cd x₁ x₂}, condRel cd x₁ x₂ →
        ((test cd).Holds ⟨x₂.regs, fun _ => 0⟩ ↔ cd.Holds ⟨x₁.regs, fun _ => 0⟩))
      (post_sound : ∀ {cd x₁ x₂}, condRel cd x₁ x₂ →
        peakOk (fun t => (x₁.addressSpaces t).frontier) →
        CodeExecPeak w₂ post x₂
          (fun y₂ pk => dataRel x₁ y₂ ∧ pk ≤ peakMap (fun t => (x₁.addressSpaces t).frontier))
          tPost) :
      Sound w₂ dataRel peakOk peakMap c (.gadget pre test post)

/-- Extra single-step budget condition needed by `CodeMacro.Sound.toSubprogSimProg` when `p₁`
contains `Instr.branch`, for the trailing jump after each flat-branch arm's `post` gadget; `True`
for `CondLowering.direct`. -/
@[expose] def CondLowering.Sound.ProgBranchOk {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₂]
    {σ₂ : AddressSpaceSig ι₂} {B₂ : Basis} {r₁ r₂ w₂ c : ℕ}
    {dataRel : Data ι₁ r₁ → Data ι₂ r₂ → Prop}
    {peakOk : (ι₁ → ℕ) → Prop} {peakMap : (ι₁ → ℕ) → (ι₂ → ℕ)}
    {cl : CondLowering σ₂ B₂ r₁ r₂}
    (h : cl.Sound w₂ dataRel peakOk peakMap c) : Prop :=
  match cl, h with
  | .direct _, _ => True
  | .gadget .., .gadget _ tPre tPost .. => tPre + 1 + tPost + 1 ≤ c

/-- Per-gadget `(c, q)` soundness certificate for a `CodeMacro` from CPU width `w₁` to `w₂`. -/
structure CodeMacro.Sound {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁] [DecidableEq ι₂]
    {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ : ℕ}
    (M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂) (w₁ w₂ : ℕ) : Type (max u₁ u₂) where
  /-- Data-level simulation relation held at source instruction boundaries. -/
  dataRel : Data ι₁ r₁ → Data ι₂ r₂ → Prop
  /-- Admissible source data operations (for example, literal bit-length bounds). -/
  opOk : Op σ₁ B₁ r₁ → Prop
  /-- Gate enabling `rand_sound`; set to `False` for deterministic-only macros with a placeholder
  `fRand` consumed via `toSubprogSimDet` or on `rand`-free programs via `toSubprogSim` and
  `toSubprogSimProg`. -/
  randOk : Prop
  /-- Admissible source peak-frontier profiles. -/
  peakOk : (ι₁ → ℕ) → Prop
  /-- `peakOk` is downward-closed under the pointwise order. -/
  peakOk_anti : ∀ {f g}, f ≤ g → peakOk g → peakOk f
  /-- Map from source peak-frontier profiles to target peak-frontier bounds. -/
  peakMap : (ι₁ → ℕ) → (ι₂ → ℕ)
  /-- `peakMap` is pointwise monotone. -/
  peakMap_mono : Monotone peakMap
  /-- Per-step (and per-retry-round) target step-count bound. -/
  c : ℕ
  /-- Positivity of `c`. -/
  c_pos : 1 ≤ c
  /-- Uniform upper bound on the per-round retry probability of `M.fRand`. -/
  q : ℝ≥0∞
  /-- Strict sub-unit retry bound. -/
  q_lt_one : q < 1
  /-- `dataRel`-related states satisfy the mapped frontier bound. -/
  frontier_le : ∀ {x₁ x₂}, dataRel x₁ x₂ →
    (fun t => (x₂.addressSpaces t).frontier) ≤ peakMap (fun t => (x₁.addressSpaces t).frontier)
  /-- Every admissible `Op` gadget emits at least one instruction, ruling out zero-step
  stuttering. -/
  op_size_pos : ∀ {o}, opOk o → 0 < (M.fOp o).size
  /-- Every succeeding admissible `Op` is simulated by `M.fOp o` within `c` steps and the mapped
  maximum of pre-step and post-step frontiers. -/
  op_sound : ∀ {o x₁ y₁ x₂}, opOk o → dataRel x₁ x₂ → o.eval w₁ x₁ = some y₁ →
    peakOk ((fun t => (x₁.addressSpaces t).frontier) ⊔
      (fun t => (y₁.addressSpaces t).frontier)) →
    CodeExecPeak w₂ (M.fOp o) x₂
      (fun y₂ pk => dataRel y₁ y₂ ∧
        pk ≤ peakMap ((fun t => (x₁.addressSpaces t).frontier) ⊔
          (fun t => (y₁.addressSpaces t).frontier))) c
  /-- When `randOk` holds, every assembled `M.fRand dst src` simulates `Instr.rand dst src` via a
  `(c, q)` `GeomExec` ending at the gadget's fall-through address. -/
  rand_sound : randOk → ∀ {dst src x₁ x₂ p₂ pc₂}, dataRel x₁ x₂ →
    Fits w₁ (x₁.regs src) → peakOk (fun t => (x₁.addressSpaces t).frontier) →
    Contains p₂ pc₂ ((M.fRand dst src).assemble pc₂) →
    GeomExec w₂ p₂ ⟨pc₂, x₂⟩ (peakMap fun t => (x₁.addressSpaces t).frontier) c q
      (ProbComp.unifFin (x₁.regs src)).eval
      (fun j s₂' => s₂'.pc = pc₂ + (M.fRand dst src).size ∧
        dataRel (x₁.set dst j.val) s₂'.data)
  /-- Soundness certificate for `M.fCond`. -/
  condSound : M.fCond.Sound w₂ dataRel peakOk peakMap c

/-- Predicate asserting that `M.fRand` lowers each non-faulting `Instr.rand` to a deterministic
prefix, one target `Instr.rand` with the same bound, and a deterministic outcome-dependent suffix
ending at the gadget's fall-through address within `c` total steps. Parameterized directly by the
relation and bounds so callers can use it to construct `CodeMacro.Sound.rand_sound` (with `q = 0`)
as well as `StepSimCore.IsSingleRand`. -/
@[expose] def CodeMacro.SingleRand {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₂]
    {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ : ℕ}
    (M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂) (w₁ w₂ : ℕ)
    (dataRel : Data ι₁ r₁ → Data ι₂ r₂ → Prop)
    (peakOk : (ι₁ → ℕ) → Prop) (peakMap : (ι₁ → ℕ) → (ι₂ → ℕ)) (c : ℕ) : Prop :=
  ∀ {dst src x₁ x₂ p₂ pc₂}, dataRel x₁ x₂ →
    Fits w₁ (x₁.regs src) → peakOk (fun t => (x₁.addressSpaces t).frontier) →
    Contains p₂ pc₂ ((M.fRand dst src).assemble pc₂) →
    ∃ s₂a ka dst' src',
      DetReach w₂ p₂ (peakMap fun t => (x₁.addressSpaces t).frontier) ⟨pc₂, x₂⟩ s₂a ka ∧
      p₂[s₂a.pc]? = some (.rand dst' src') ∧
      s₂a.data.regs src' = x₁.regs src ∧
      Fits w₂ (s₂a.data.regs src') ∧
      ∀ j : Fin (x₁.regs src + 1), ∃ y₂ kb,
        ka + 1 + kb ≤ c ∧
        DetReach w₂ p₂ (peakMap fun t => (x₁.addressSpaces t).frontier)
          ⟨s₂a.pc + 1, s₂a.data.set dst' j.val⟩ ⟨pc₂ + (M.fRand dst src).size, y₂⟩ kb ∧
        dataRel (x₁.set dst j.val) y₂

/-- Discharge a strict (`q = 0`) `CodeMacro.Sound.rand_sound` obligation from
`CodeMacro.SingleRand`. -/
theorem CodeMacro.SingleRand.geomExec {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₂]
    {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ w₁ w₂ c : ℕ}
    {M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂} {dataRel : Data ι₁ r₁ → Data ι₂ r₂ → Prop}
    {peakOk : (ι₁ → ℕ) → Prop} {peakMap : (ι₁ → ℕ) → (ι₂ → ℕ)}
    (h : M.SingleRand w₁ w₂ dataRel peakOk peakMap c)
    {dst src : Fin r₁} {x₁ : Data ι₁ r₁} {x₂ : Data ι₂ r₂} {p₂ : Program σ₂ B₂ r₂} {pc₂ : ℕ}
    (hrel : dataRel x₁ x₂) (hfit : Fits w₁ (x₁.regs src))
    (hok : peakOk fun t => (x₁.addressSpaces t).frontier)
    (hp : Contains p₂ pc₂ ((M.fRand dst src).assemble pc₂)) :
    GeomExec w₂ p₂ ⟨pc₂, x₂⟩ (peakMap fun t => (x₁.addressSpaces t).frontier) c 0
      (ProbComp.unifFin (x₁.regs src)).eval
      (fun j s₂' => s₂'.pc = pc₂ + (M.fRand dst src).size ∧
        dataRel (x₁.set dst j.val) s₂'.data) := by
  obtain ⟨s₂a, ka, dst', src', hpre, hpc, hb, hfit', hpost⟩ := h hrel hfit hok hp
  refine GeomExec.of_singleRand hpre hpc hb hfit' fun j => ?_
  obtain ⟨y₂, kb, hkb, hdr, hr⟩ := hpost j
  exact ⟨⟨pc₂ + (M.fRand dst src).size, y₂⟩, kb, hkb, hdr, rfl, hr⟩

/-! ## Structured-code simulation -/

namespace CodeMacro

section Gadget

variable {ι₁ : Type u₁} {ι₂ : Type u₂}
  {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ : ℕ}

private def asGadget (M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂) : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂ :=
  match M.fCond with
  | .direct test => ⟨M.fOp, M.fRand, .gadget (fun _ => .skip) test .skip⟩
  | .gadget pre test post => ⟨M.fOp, M.fRand, .gadget pre test post⟩

private theorem assemble_compileCode_asGadget (M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂)
    (code : Code σ₁ B₁ r₁) (pc : ℕ) :
    (M.asGadget.compileCode code).assemble pc = (M.compileCode code).assemble pc := by
  rcases M with ⟨fOp, fRand, test | ⟨pre, test, post⟩⟩
  · dsimp only [asGadget]
    have hsz (d : Code σ₁ B₁ r₁) :
        ((⟨fOp, fRand, .gadget (fun _ => .skip) test .skip⟩ : CodeMacro ..).compileCode d).size =
          ((⟨fOp, fRand, .direct test⟩ : CodeMacro ..).compileCode d).size := by
      induction d with
      | skip => rfl
      | op a => cases a <;> rfl
      | _ => simp_all [compileCode]
    induction code generalizing pc with
    | skip => rfl
    | op a => cases a <;> rfl
    | seq c₁ _ ih₁ ih₂ =>
      simp only [compileCode, Code.assemble, Cslib.Program.Code.assemble] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂, hsz c₁]
    | branch _ pos neg ihp ihn =>
      simp only [compileCode, Code.assemble, Cslib.Program.Code.assemble,
        Cslib.Program.Code.size, List.nil_append, Nat.add_zero, Nat.zero_add] at ihp ihn ⊢
      rw [ihp, ihn, hsz pos, hsz neg]
    | loop _ body ih | loopUntil _ body ih =>
      simp only [compileCode, Code.assemble, Cslib.Program.Code.assemble,
        Cslib.Program.Code.size, List.nil_append, List.append_nil, Nat.add_zero,
        Nat.zero_add] at ih ⊢
      rw [ih, hsz body]
  · rfl

private theorem halt_not_mem_assemble (code : Code σ₁ B₁ r₁) (pc : ℕ) :
    ∀ i ∈ code.assemble pc, i ≠ .halt := by
  classical
  rw [Code.assemble_eq_flatMachine 0]
  refine (Cslib.Program.Code.forall_mem_assemble_iff (flatMachine 0 σ₁ B₁ r₁) code pc
    (· ≠ .halt) (fun _ => by simp [flatMachine]) (fun _ _ => by simp [flatMachine])).mpr ?_
  rintro (_ | _) _ <;> simp [flatMachine, Atom.toInstr]

private abbrev AtRel (pc₁ pc₂ : ℕ) (R : Data ι₁ r₁ → Data ι₂ r₂ → Prop)
    (s₁ : State ι₁ r₁) (s₂ : State ι₂ r₂) : Prop :=
  s₁.pc = pc₁ ∧ s₂.pc = pc₂ ∧ R s₁.data s₂.data

private structure GadgetData [DecidableEq ι₂]
    (σ₁ : AddressSpaceSig ι₁) (B₁ : Basis) (r₁ : ℕ)
    (σ₂ : AddressSpaceSig ι₂) (B₂ : Basis) (r₂ w₂ : ℕ)
    (dataRel : Data ι₁ r₁ → Data ι₂ r₂ → Prop)
    (peakOk : (ι₁ → ℕ) → Prop) (peakMap : (ι₁ → ℕ) → (ι₂ → ℕ)) (c : ℕ) where
  fOp : Op σ₁ B₁ r₁ → Code σ₂ B₂ r₂
  fRand : Fin r₁ → Fin r₁ → Code σ₂ B₂ r₂
  pre : Cond r₁ → Code σ₂ B₂ r₂
  test : Cond r₁ → Cond r₂
  post : Code σ₂ B₂ r₂
  condRel : Cond r₁ → Data ι₁ r₁ → Data ι₂ r₂ → Prop
  tPre : ℕ
  tPost : ℕ
  steps_le : tPre + 1 + tPost ≤ c
  data_frontier_le : ∀ {x₁ x₂}, dataRel x₁ x₂ →
    (fun t => (x₂.addressSpaces t).frontier) ≤ peakMap (fun t => (x₁.addressSpaces t).frontier)
  cond_frontier_le : ∀ {cd x₁ x₂}, condRel cd x₁ x₂ →
    (fun t => (x₂.addressSpaces t).frontier) ≤ peakMap (fun t => (x₁.addressSpaces t).frontier)
  pre_sound : ∀ {cd x₁ x₂}, dataRel x₁ x₂ → peakOk (fun t => (x₁.addressSpaces t).frontier) →
    CodeExecPeak w₂ (pre cd) x₂
      (fun y₂ pk => condRel cd x₁ y₂ ∧ pk ≤ peakMap (fun t => (x₁.addressSpaces t).frontier)) tPre
  cond_iff : ∀ {cd x₁ x₂}, condRel cd x₁ x₂ →
    ((test cd).Holds ⟨x₂.regs, fun _ => 0⟩ ↔ cd.Holds ⟨x₁.regs, fun _ => 0⟩)
  post_sound : ∀ {cd x₁ x₂}, condRel cd x₁ x₂ → peakOk (fun t => (x₁.addressSpaces t).frontier) →
    CodeExecPeak w₂ post x₂
      (fun y₂ pk => dataRel x₁ y₂ ∧ pk ≤ peakMap (fun t => (x₁.addressSpaces t).frontier)) tPost

private def toGadgetData [DecidableEq ι₁] [DecidableEq ι₂] {w₁ w₂ : ℕ}
    {M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂} (S : M.Sound w₁ w₂) :
    GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ S.dataRel S.peakOk S.peakMap S.c :=
  match M.fCond, S.condSound with
  | .direct test, .direct hiff =>
    ⟨M.fOp, M.fRand, fun _ => .skip, test, .skip, fun _ => S.dataRel, 0, 0,
      by simpa using S.c_pos, S.frontier_le, S.frontier_le,
      fun hr _ => .skip ⟨hr, S.frontier_le hr⟩, hiff, fun hr _ => .skip ⟨hr, S.frontier_le hr⟩⟩
  | .gadget pre test post, .gadget cr tp tq hle hpre hiff hpost =>
    ⟨M.fOp, M.fRand, pre, test, post,
      fun cd x₁ x₂ => cr cd x₁ x₂ ∧
        (fun t => (x₂.addressSpaces t).frontier) ≤
          S.peakMap (fun t => (x₁.addressSpaces t).frontier),
      tp, tq, hle, S.frontier_le, And.right,
      fun hr hok => (hpre hr hok).frontier_le.mono
        (fun _ _ ⟨⟨hc, hpk⟩, hfl⟩ => ⟨⟨hc, fun t => (hfl t).trans (hpk t)⟩, hpk⟩) le_rfl,
      fun h => hiff h.1, fun h hok => hpost h.1 hok⟩

namespace GadgetData

variable [DecidableEq ι₂] {w₁ w₂ c : ℕ} {dataRel : Data ι₁ r₁ → Data ι₂ r₂ → Prop}
  {peakOk : (ι₁ → ℕ) → Prop} {peakMap : (ι₁ → ℕ) → (ι₂ → ℕ)}
  {p₁ : Program σ₁ B₁ r₁} {p₂ : Program σ₂ B₂ r₂}
  {pc₁ pc₂ : ℕ} {s₁ s₁' : State ι₁ r₁} {s₂ : State ι₂ r₂}

private abbrev comp (G : GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ dataRel peakOk peakMap c) :
    Code σ₁ B₁ r₁ → Code σ₂ B₂ r₂ :=
  (⟨G.fOp, G.fRand, .gadget G.pre G.test G.post⟩ : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂).compileCode

private def inBlock (G : GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ dataRel peakOk peakMap c) :
    Code σ₁ B₁ r₁ → ℕ → ℕ → State ι₁ r₁ → State ι₂ r₂ → Prop
  | .skip, _, _, _, _ => False
  | .op _, pc₁, pc₂, s₁, s₂ | .rand _ _, pc₁, pc₂, s₁, s₂ => AtRel pc₁ pc₂ dataRel s₁ s₂
  | .seq c₁ c₂, pc₁, pc₂, s₁, s₂ =>
    inBlock G c₁ pc₁ pc₂ s₁ s₂ ∨
      inBlock G c₂ (pc₁ + c₁.size) (pc₂ + (G.comp c₁).size) s₁ s₂
  | .branch cd pos neg, pc₁, pc₂, s₁, s₂ =>
    let br₂ := pc₂ + (G.pre cd).size
    let negSz := (G.comp neg).size
    AtRel pc₁ pc₂ dataRel s₁ s₂ ∨
      inBlock G neg (pc₁ + 1) (br₂ + 1 + G.post.size) s₁ s₂ ∨
      AtRel (pc₁ + 1 + neg.size) (br₂ + 1 + G.post.size + negSz) dataRel s₁ s₂ ∨
      inBlock G pos (pc₁ + neg.size + 2) (br₂ + (G.post.size + negSz) + 2 + G.post.size) s₁ s₂
  | .loop cd body, pc₁, pc₂, s₁, s₂ =>
    let lp₂ := pc₂ + (G.pre cd).size
    AtRel pc₁ pc₂ dataRel s₁ s₂ ∨
      AtRel pc₁ lp₂ (G.condRel cd) s₁ s₂ ∨
      AtRel (pc₁ + 1) (lp₂ + 1) (G.condRel cd) s₁ s₂ ∨
      inBlock G body (pc₁ + 2) (lp₂ + 2 + G.post.size) s₁ s₂ ∨
      AtRel (pc₁ + 2 + body.size) (lp₂ + 2 + G.post.size + (G.comp body).size) dataRel s₁ s₂
  | .loopUntil cd body, pc₁, pc₂, s₁, s₂ =>
    let lp₂ := pc₂ + (G.pre cd).size
    AtRel pc₁ pc₂ dataRel s₁ s₂ ∨
      AtRel pc₁ lp₂ (G.condRel cd) s₁ s₂ ∨
      inBlock G body (pc₁ + 1) (lp₂ + 1 + G.post.size) s₁ s₂ ∨
      AtRel (pc₁ + 1 + body.size) (lp₂ + 1 + G.post.size + (G.comp body).size) dataRel s₁ s₂

private abbrev inOrExit (G : GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ dataRel peakOk peakMap c)
    (code : Code σ₁ B₁ r₁) (pc₁ pc₂ : ℕ) (s₁ : State ι₁ r₁) (s₂ : State ι₂ r₂) : Prop :=
  G.inBlock code pc₁ pc₂ s₁ s₂ ∨
    AtRel (pc₁ + code.size) (pc₂ + (G.comp code).size) dataRel s₁ s₂

private theorem inOrExit_seq_right
    {G : GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ dataRel peakOk peakMap c} {c₁ c₂ : Code σ₁ B₁ r₁}
    (h : G.inOrExit c₂ (pc₁ + c₁.size) (pc₂ + (G.comp c₁).size) s₁ s₂) :
    G.inOrExit (.seq c₁ c₂) pc₁ pc₂ s₁ s₂ :=
  h.elim (Or.inl ∘ Or.inr) fun ⟨a, b, d⟩ =>
    Or.inr ⟨by simpa [Nat.add_assoc] using a,
      by simpa [comp, compileCode, Nat.add_assoc] using b, d⟩

private theorem inOrExit_branch_pos
    {G : GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ dataRel peakOk peakMap c}
    {cd : Cond r₁} {pos neg : Code σ₁ B₁ r₁}
    (h : G.inOrExit pos (pc₁ + neg.size + 2)
      (pc₂ + (G.pre cd).size + (G.post.size + (G.comp neg).size) + 2 + G.post.size) s₁ s₂) :
    G.inOrExit (.branch cd pos neg) pc₁ pc₂ s₁ s₂ := by
  rcases h with hin | ⟨a, b, d⟩
  · exact Or.inl (Or.inr (Or.inr (Or.inr hin)))
  · refine Or.inr ⟨?_, ?_, d⟩
    · simp only [Cslib.Program.Code.size] at a ⊢
      omega
    · simp only [comp, compileCode, Cslib.Program.Code.size] at b ⊢
      omega

private theorem inOrExit_entry
    {G : GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ dataRel peakOk peakMap c}
    (code : Code σ₁ B₁ r₁) (h : AtRel pc₁ pc₂ dataRel s₁ s₂) :
    G.inOrExit code pc₁ pc₂ s₁ s₂ := by
  induction code generalizing pc₁ pc₂ with
  | skip => exact Or.inr h
  | op a => cases a <;> exact Or.inl h
  | seq _ _ ih₁ ih₂ => exact (ih₁ h).elim (Or.inl ∘ Or.inl) (inOrExit_seq_right ∘ ih₂)
  | branch _ _ _ _ _ | loop _ _ _ | loopUntil _ _ _ => exact Or.inl (Or.inl h)

private theorem inBlock_pc_lt
    {G : GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ dataRel peakOk peakMap c}
    {code : Code σ₁ B₁ r₁} (h : G.inBlock code pc₁ pc₂ s₁ s₂) :
    s₁.pc < pc₁ + code.size := by
  induction code generalizing pc₁ pc₂ with
  | skip => exact h.elim
  | op a => cases a <;> exact h.1.trans_lt (Nat.lt_succ_self _)
  | seq _ _ ih₁ ih₂ =>
    simp only [Cslib.Program.Code.size]
    rcases h with h | h <;> have := (by first | exact ih₁ h | exact ih₂ h) <;> omega
  | branch _ _ _ ihp ihn =>
    simp only [Cslib.Program.Code.size]
    rcases h with ⟨h1, _⟩ | h | ⟨h1, _⟩ | h <;>
      first | omega | exact (ihn h).trans_le (by omega) | exact (ihp h).trans_le (by omega)
  | loop _ _ ih =>
    simp only [Cslib.Program.Code.size]
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | h | ⟨h1, _⟩ <;>
      first | omega | exact lt_of_lt_of_le (ih h) (by omega)
  | loopUntil _ _ ih =>
    simp only [Cslib.Program.Code.size]
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | h | ⟨h1, _⟩ <;>
      first | omega | exact lt_of_lt_of_le (ih h) (by omega)

private theorem inBlock_frontier_le
    {G : GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ dataRel peakOk peakMap c}
    {code : Code σ₁ B₁ r₁} (h : G.inBlock code pc₁ pc₂ s₁ s₂) :
    frontierOf s₂ ≤ peakMap (frontierOf s₁) := by
  induction code generalizing pc₁ pc₂ with
  | skip => exact h.elim
  | op a => cases a <;> exact G.data_frontier_le h.2.2
  | seq _ _ ih₁ ih₂ => exact h.elim ih₁ ih₂
  | branch _ _ _ ihp ihn =>
    rcases h with ⟨_, _, hr⟩ | h | ⟨_, _, hr⟩ | h <;>
      first | exact G.data_frontier_le hr | exact ihn h | exact ihp h
  | loop _ _ ih =>
    rcases h with ⟨_, _, hr⟩ | ⟨_, _, hr⟩ | ⟨_, _, hr⟩ | h | ⟨_, _, hr⟩ <;>
      first | exact G.data_frontier_le hr | exact G.cond_frontier_le hr | exact ih h
  | loopUntil _ _ ih =>
    rcases h with ⟨_, _, hr⟩ | ⟨_, _, hr⟩ | h | ⟨_, _, hr⟩ <;>
      first | exact G.data_frontier_le hr | exact G.cond_frontier_le hr | exact ih h

private theorem enter_cond (G : GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ dataRel peakOk peakMap c)
    {cd : Cond r₁} (hpre : Contains p₂ pc₂ ((G.pre cd).assemble pc₂))
    (hok : peakOk (frontierOf s₁))
    (h : AtRel pc₁ pc₂ dataRel s₁ s₂ ∨ AtRel pc₁ (pc₂ + (G.pre cd).size) (G.condRel cd) s₁ s₂) :
    ∃ y₂ k₁, k₁ ≤ G.tPre ∧ G.condRel cd s₁.data y₂ ∧
      DetReach w₂ p₂ (peakMap (frontierOf s₁)) s₂ ⟨pc₂ + (G.pre cd).size, y₂⟩ k₁ := by
  rcases h with ⟨_, h2, hr⟩ | ⟨_, h2, hr⟩
  · obtain ⟨y₂, k₁, hk₁, _, hcr, hdr⟩ := detReach_of_exec_le (G.pre_sound hr hok) hpre
    exact ⟨y₂, k₁, hk₁, hcr, by rwa [show s₂ = ⟨pc₂, s₂.data⟩ from State.ext h2 rfl]⟩
  · refine ⟨s₂.data, 0, Nat.zero_le _, hr, ?_⟩
    rw [show s₂ = ⟨pc₂ + (G.pre cd).size, s₂.data⟩ from State.ext h2 rfl]
    exact .refl (G.cond_frontier_le hr)

private theorem branch_post (G : GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ dataRel peakOk peakMap c)
    {brPc tgt postPc k₁ : ℕ} {cd : Cond r₁} {x₁ : Data ι₁ r₁} {y₂ : Data ι₂ r₂}
    (hdr₁ : DetReach w₂ p₂ (peakMap fun t => (x₁.addressSpaces t).frontier) s₂ ⟨brPc, y₂⟩ k₁)
    (hk₁ : k₁ ≤ G.tPre) (hcr : G.condRel cd x₁ y₂)
    (hok : peakOk fun t => (x₁.addressSpaces t).frontier)
    (hbr : p₂[brPc]? = some (.branch (G.test cd) tgt))
    (hgo : (if (G.test cd).Holds ⟨y₂.regs, fun _ => 0⟩ then tgt else brPc + 1) = postPc)
    (hpost : Contains p₂ postPc (G.post.assemble postPc)) :
    ∃ z₂ k, 1 ≤ k ∧ k ≤ G.tPre + 1 + G.tPost ∧ dataRel x₁ z₂ ∧
      DetReach w₂ p₂ (peakMap fun t => (x₁.addressSpaces t).frontier)
        s₂ ⟨postPc + G.post.size, z₂⟩ k := by
  obtain ⟨z₂, k₂, hk₂, _, hr, hdr₂⟩ := detReach_of_exec_le (G.post_sound hcr hok) hpost
  have h1 := detReach_single (G.cond_frontier_le hcr)
    (show step w₂ p₂ ⟨brPc, y₂⟩ = .next ⟨postPc, y₂⟩ by simp [step, hbr, hgo])
    (G.cond_frontier_le hcr)
  exact ⟨z₂, k₁ + 1 + k₂, by omega, by omega, hr, (hdr₁.trans h1).trans hdr₂⟩

private abbrev StepTo (w₂ c : ℕ) (p₂ : Program σ₂ B₂ r₂) (pk : ι₂ → ℕ)
    (s₂ : State ι₂ r₂) (P : State ι₂ r₂ → Prop) : Prop :=
  ∃ s₂' k, 1 ≤ k ∧ k ≤ c ∧ DetReach w₂ p₂ pk s₂ s₂' k ∧ P s₂'

private theorem stepTo_mono {pk : ι₂ → ℕ} {P Q : State ι₂ r₂ → Prop}
    (h : StepTo w₂ c p₂ pk s₂ P) (himp : ∀ s₂', P s₂' → Q s₂') : StepTo w₂ c p₂ pk s₂ Q :=
  let ⟨s₂', k, h1, h2, hdr, hp⟩ := h
  ⟨s₂', k, h1, h2, hdr, himp s₂' hp⟩

private theorem back_jump [DecidableEq ι₁]
    (G : GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ dataRel peakOk peakMap c)
    {jpc₁ prePc lp₂ : ℕ} {cd : Cond r₁}
    (hat : AtRel jpc₁ prePc dataRel s₁ s₂) (hj₁ : p₁[jpc₁]? = some (.jump pc₁))
    (hpre : Contains p₂ prePc ((G.pre cd).assemble prePc))
    (hj₂ : p₂[prePc + (G.pre cd).size]? = some (.jump lp₂))
    (hs : step w₁ p₁ s₁ = .next s₁') (hok : peakOk (frontierOf s₁ ⊔ frontierOf s₁')) :
    StepTo w₂ c p₂ (peakMap (frontierOf s₁ ⊔ frontierOf s₁')) s₂
      (AtRel pc₁ lp₂ (G.condRel cd) s₁') := by
  obtain ⟨h1, h2, hr⟩ := hat
  simp only [step, h1, hj₁, Outcome.next.injEq] at hs
  subst hs
  rw [frontierOf_sup_mk] at hok ⊢
  obtain ⟨y₂, k₁, hk₁, _, hcr, hdr₁⟩ := detReach_of_exec_le (G.pre_sound hr hok) hpre
  have hle := G.steps_le
  refine ⟨⟨lp₂, y₂⟩, k₁ + 1, by omega, by omega, ?_, rfl, rfl, hcr⟩
  rw [show s₂ = ⟨prePc, s₂.data⟩ from State.ext h2 rfl]
  exact hdr₁.trans (detReach_jump (G.cond_frontier_le hcr) hj₂)

private theorem det_branch [DecidableEq ι₁]
    {G : GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ dataRel peakOk peakMap c}
    {cd : Cond r₁} {pos neg : Code σ₁ B₁ r₁}
    (hp₁ : Contains p₁ pc₁ ((Code.branch cd pos neg).assemble pc₁))
    (hp₂ : Contains p₂ pc₂ ((G.comp (.branch cd pos neg)).assemble pc₂))
    (hs : step w₁ p₁ s₁ = .next s₁') (hok : peakOk (frontierOf s₁ ⊔ frontierOf s₁'))
    (hrel : AtRel pc₁ pc₂ dataRel s₁ s₂ ∨
      AtRel (pc₁ + 1 + neg.size)
        (pc₂ + (G.pre cd).size + 1 + G.post.size + (G.comp neg).size) dataRel s₁ s₂) :
    StepTo w₂ c p₂ (peakMap (frontierOf s₁ ⊔ frontierOf s₁')) s₂
      (G.inOrExit (.branch cd pos neg) pc₁ pc₂ s₁') := by
  have hbr₂ := contains_seq_right hp₂
  have hle := G.steps_le
  rcases hrel with hat | ⟨h1, h2, hr⟩
  · simp only [step, hat.1, hp₁.head, Outcome.next.injEq] at hs
    subst hs
    rw [frontierOf_sup_mk] at hok ⊢
    obtain ⟨y₂, k₁, hk₁, hcr, hdr₁⟩ := G.enter_cond hp₂.append_left hok (Or.inl hat)
    by_cases hcd : cd.Holds ⟨s₁.data.regs, fun _ => 0⟩
    · obtain ⟨z₂, k, hk1, hk2, hdz, hdr⟩ := G.branch_post hdr₁ hk₁ hcr hok hbr₂.head
        (ite_eq_left ((G.cond_iff hcr).mpr hcd)) (contains_branch_pos hbr₂).append_left
      refine ⟨_, k, hk1, hk2.trans hle, hdr, ?_⟩
      simp only [hcd, ↓reduceIte]
      exact inOrExit_branch_pos (inOrExit_entry pos ⟨rfl, rfl, hdz⟩)
    · obtain ⟨z₂, k, hk1, hk2, hdz, hdr⟩ := G.branch_post hdr₁ hk₁ hcr hok hbr₂.head
        (ite_eq_right (mt (G.cond_iff hcr).mp hcd)) hbr₂.cons_tail.append_left.append_left
      refine ⟨_, k, hk1, hk2.trans hle, hdr, ?_⟩
      simp only [hcd, ↓reduceIte]
      exact (inOrExit_entry neg ⟨rfl, rfl, hdz⟩).elim
        (fun x => Or.inl (Or.inr (Or.inl x))) (fun x => Or.inl (Or.inr (Or.inr (Or.inl x))))
  · simp only [step, h1, contains_branch_jump hp₁, Outcome.next.injEq] at hs
    subst hs
    rw [frontierOf_sup_mk]
    have hj₂ := contains_branch_jump hbr₂
    simp only [Cslib.Program.Code.size, ← Nat.add_assoc] at hj₂
    have hst : step w₂ p₂ s₂ = .next ⟨pc₂ + (G.comp (.branch cd pos neg)).size, s₂.data⟩ := by
      dsimp only [comp] at h2
      rw [step, h2, hj₂]
      simp only [comp, compileCode, Cslib.Program.Code.size, Nat.add_assoc]
    exact ⟨_, 1, le_rfl, by omega,
      detReach_single (G.data_frontier_le hr) hst (G.data_frontier_le hr),
      Or.inr ⟨by simp only [Cslib.Program.Code.size, Nat.add_assoc], rfl, hr⟩⟩

private theorem det_loop_head [DecidableEq ι₁]
    {G : GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ dataRel peakOk peakMap c}
    {cd : Cond r₁} {body : Code σ₁ B₁ r₁}
    (hp₁ : Contains p₁ pc₁ ((Code.loop cd body).assemble pc₁))
    (hp₂ : Contains p₂ pc₂ ((G.comp (.loop cd body)).assemble pc₂))
    (hs : step w₁ p₁ s₁ = .next s₁') (hok : peakOk (frontierOf s₁ ⊔ frontierOf s₁'))
    (hrel : (AtRel pc₁ pc₂ dataRel s₁ s₂ ∨
        AtRel pc₁ (pc₂ + (G.pre cd).size) (G.condRel cd) s₁ s₂) ∨
      AtRel (pc₁ + 1) (pc₂ + (G.pre cd).size + 1) (G.condRel cd) s₁ s₂) :
    StepTo w₂ c p₂ (peakMap (frontierOf s₁ ⊔ frontierOf s₁')) s₂
      (G.inOrExit (.loop cd body) pc₁ pc₂ s₁') := by
  have hrest := contains_seq_right hp₂
  have hlp := hrest.append_left
  have hle := G.steps_le
  rcases hrel with hat | ⟨h1, h2, hcr⟩
  · simp only [step, hat.elim And.left And.left, hp₁.head, Outcome.next.injEq] at hs
    subst hs
    rw [frontierOf_sup_mk] at hok ⊢
    obtain ⟨y₂, k₁, hk₁, hcr, hdr₁⟩ := G.enter_cond hp₂.append_left hok hat
    by_cases hcd : cd.Holds ⟨s₁.data.regs, fun _ => 0⟩
    · obtain ⟨z₂, k, hk1, hk2, hdz, hdr⟩ := G.branch_post hdr₁ hk₁ hcr hok hlp.head
        (ite_eq_left ((G.cond_iff hcr).mpr hcd)) (contains_loop_body hlp).append_left
      refine ⟨_, k, hk1, hk2.trans hle, hdr, ?_⟩
      simp only [hcd, ↓reduceIte]
      exact Or.inl (Or.inr (Or.inr (Or.inr (inOrExit_entry body ⟨rfl, rfl, hdz⟩))))
    · have hst := detReach_single (G.cond_frontier_le hcr)
        (show step w₂ p₂ ⟨pc₂ + (G.pre cd).size, y₂⟩ =
          .next ⟨pc₂ + (G.pre cd).size + 1, y₂⟩ by
            simp [step, hlp.head, mt (G.cond_iff hcr).mp hcd])
        (G.cond_frontier_le hcr)
      refine ⟨_, k₁ + 1, by omega, by omega, hdr₁.trans hst, ?_⟩
      simp only [hcd, ↓reduceIte]
      exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, hcr⟩)))
  · simp only [step, h1, hp₁.cons_tail.head, Outcome.next.injEq] at hs
    subst hs
    rw [frontierOf_sup_mk] at hok ⊢
    obtain ⟨z₂, k₂, hk₂, _, hdz, hdr₂⟩ :=
      detReach_of_exec_le (G.post_sound hcr hok) (contains_seq_right hrest)
    have hj : step w₂ p₂ s₂ = .next ⟨pc₂ + (G.pre cd).size +
        (Code.loop (G.test cd) (.seq G.post (.seq (G.comp body) (G.pre cd)))).size, s₂.data⟩ := by
      rw [step, h2, hlp.cons_tail.head]
      simp only [Cslib.Program.Code.size, comp, Nat.add_assoc]
    have hst := detReach_single (G.cond_frontier_le hcr) hj (G.cond_frontier_le hcr)
    refine ⟨_, 1 + k₂, by omega, by omega, hst.trans hdr₂, Or.inr ⟨?_, ?_, hdz⟩⟩
    · simp only [Cslib.Program.Code.size, Nat.add_assoc]
    · simp only [comp, compileCode, Cslib.Program.Code.size, Nat.add_assoc]

private theorem det_loopUntil_head [DecidableEq ι₁]
    {G : GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ dataRel peakOk peakMap c}
    {cd : Cond r₁} {body : Code σ₁ B₁ r₁}
    (hp₁ : Contains p₁ pc₁ ((Code.loopUntil cd body).assemble pc₁))
    (hp₂ : Contains p₂ pc₂ ((G.comp (.loopUntil cd body)).assemble pc₂))
    (hs : step w₁ p₁ s₁ = .next s₁') (hok : peakOk (frontierOf s₁ ⊔ frontierOf s₁'))
    (hrel : AtRel pc₁ pc₂ dataRel s₁ s₂ ∨
      AtRel pc₁ (pc₂ + (G.pre cd).size) (G.condRel cd) s₁ s₂) :
    StepTo w₂ c p₂ (peakMap (frontierOf s₁ ⊔ frontierOf s₁')) s₂
      (G.inOrExit (.loopUntil cd body) pc₁ pc₂ s₁') := by
  have hrest := contains_seq_right hp₂
  have hlp := hrest.append_left
  have hle := G.steps_le
  simp only [step, hrel.elim And.left And.left, hp₁.head, Outcome.next.injEq] at hs
  subst hs
  rw [frontierOf_sup_mk] at hok ⊢
  obtain ⟨y₂, k₁, hk₁, hcr, hdr₁⟩ := G.enter_cond hp₂.append_left hok hrel
  by_cases hcd : cd.Holds ⟨s₁.data.regs, fun _ => 0⟩
  · obtain ⟨z₂, k, hk1, hk2, hdz, hdr⟩ := G.branch_post hdr₁ hk₁ hcr hok hlp.head
      (by simp [(G.cond_iff hcr).mpr hcd, Nat.add_assoc]) (contains_seq_right hrest)
    refine ⟨_, k, hk1, hk2.trans hle, hdr, Or.inr ⟨?_, ?_, hdz⟩⟩
    · simp [hcd, Nat.add_assoc]
    · simp [comp, compileCode, Nat.add_assoc]
  · obtain ⟨z₂, k, hk1, hk2, hdz, hdr⟩ := G.branch_post hdr₁ hk₁ hcr hok hlp.head
      (ite_eq_right (mt (G.cond_iff hcr).mp hcd)) hlp.cons_tail.append_left.append_left
    refine ⟨_, k, hk1, hk2.trans hle, hdr, ?_⟩
    simp only [hcd, ↓reduceIte]
    exact Or.inl (Or.inr (Or.inr (inOrExit_entry body ⟨rfl, rfl, hdz⟩)))

private theorem inBlock_at_rand
    {G : GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ dataRel peakOk peakMap c}
    {code : Code σ₁ B₁ r₁} {dst src : Fin r₁}
    (hp₁ : Contains p₁ pc₁ (code.assemble pc₁))
    (hp₂ : Contains p₂ pc₂ ((G.comp code).assemble pc₂))
    (hrel : G.inBlock code pc₁ pc₂ s₁ s₂) (hr : p₁[s₁.pc]? = some (.rand dst src)) :
    dataRel s₁.data s₂.data ∧ Contains p₂ s₂.pc ((G.fRand dst src).assemble s₂.pc) ∧
      Atom.rand dst src ∈ code.ops ∧
      ∀ y₁ y₂, dataRel y₁ y₂ →
        G.inOrExit code pc₁ pc₂ ⟨s₁.pc + 1, y₁⟩ ⟨s₂.pc + (G.fRand dst src).size, y₂⟩ := by
  induction code generalizing pc₁ pc₂ with
  | skip => exact hrel.elim
  | op a =>
    cases a with
    | op _ => simp [hrel.1, hp₁.head, Atom.toInstr] at hr
    | rand d s =>
      obtain ⟨h1, h2, hd⟩ := hrel
      have heq := hp₁.head
      simp only [Atom.toInstr] at heq
      cases Option.some.inj ((h1 ▸ hr).symm.trans heq)
      exact ⟨hd, h2 ▸ hp₂, by simp, fun _ _ hy =>
        Or.inr ⟨by simp [h1], by simp [h2, comp, compileCode], hy⟩⟩
  | seq _ c₂ ih₁ ih₂ =>
    rcases hrel with h | h
    · obtain ⟨hd, hc, hm, hk⟩ := ih₁ hp₁.append_left hp₂.append_left h
      exact ⟨hd, hc, by simp [hm], fun y₁ y₂ hy => (hk y₁ y₂ hy).elim (Or.inl ∘ Or.inl)
        (inOrExit_seq_right ∘ inOrExit_entry c₂)⟩
    · obtain ⟨hd, hc, hm, hk⟩ := ih₂ (contains_seq_right hp₁) (contains_seq_right hp₂) h
      exact ⟨hd, hc, by simp [hm], fun y₁ y₂ hy => inOrExit_seq_right (hk y₁ y₂ hy)⟩
  | branch _ _ _ ihp ihn =>
    have hbr₂ := contains_seq_right hp₂
    rcases hrel with ⟨h1, _⟩ | h | ⟨h1, _⟩ | h
    · simp [h1, hp₁.head] at hr
    · obtain ⟨hd, hc, hm, hk⟩ := ihn hp₁.cons_tail.append_left
        (contains_seq_right hbr₂.cons_tail.append_left) h
      exact ⟨hd, hc, by simp [hm], fun y₁ y₂ hy => (hk y₁ y₂ hy).elim
        (fun x => Or.inl (Or.inr (Or.inl x))) (fun x => Or.inl (Or.inr (Or.inr (Or.inl x))))⟩
    · simp [h1, contains_branch_jump hp₁] at hr
    · obtain ⟨hd, hc, hm, hk⟩ := ihp (contains_branch_pos hp₁)
        (contains_seq_right (contains_branch_pos hbr₂)) h
      exact ⟨hd, hc, by simp [hm], fun y₁ y₂ hy => inOrExit_branch_pos (hk y₁ y₂ hy)⟩
  | loop _ _ ih =>
    have hlb := contains_seq_right (contains_loop_body (contains_seq_right hp₂).append_left)
    rcases hrel with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | h | ⟨h1, _⟩
    · simp [h1, hp₁.head] at hr
    · simp [h1, hp₁.head] at hr
    · simp [h1, hp₁.cons_tail.head] at hr
    · obtain ⟨hd, hc, hm, hk⟩ := ih (contains_loop_body hp₁) hlb.append_left h
      exact ⟨hd, hc, hm, fun y₁ y₂ hy => Or.inl (Or.inr (Or.inr (Or.inr (hk y₁ y₂ hy))))⟩
    · simp [h1, contains_loop_back hp₁] at hr
  | loopUntil _ _ ih =>
    have hlb := contains_seq_right (contains_seq_right hp₂).append_left.cons_tail.append_left
    rcases hrel with ⟨h1, _⟩ | ⟨h1, _⟩ | h | ⟨h1, _⟩
    · simp [h1, hp₁.head] at hr
    · simp [h1, hp₁.head] at hr
    · obtain ⟨hd, hc, hm, hk⟩ := ih hp₁.cons_tail.append_left hlb.append_left h
      exact ⟨hd, hc, hm, fun y₁ y₂ hy => Or.inl (Or.inr (Or.inr (hk y₁ y₂ hy)))⟩
    · simp [h1, contains_loopUntil_back hp₁] at hr

end GadgetData

private theorem toGadgetData_comp [DecidableEq ι₁] [DecidableEq ι₂] {w₁ w₂ : ℕ}
    {M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂} (S : M.Sound w₁ w₂) :
    (toGadgetData S).comp = M.asGadget.compileCode ∧ (toGadgetData S).fRand = M.fRand ∧
      (toGadgetData S).fOp = M.fOp := by
  rcases M with ⟨_, _, _⟩
  rcases S with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cs⟩
  cases cs <;> exact ⟨rfl, rfl, rfl⟩

private theorem det_op [DecidableEq ι₁] [DecidableEq ι₂] {w₁ w₂ : ℕ}
    {M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂} (S : M.Sound w₁ w₂) {o : Op σ₁ B₁ r₁}
    {p₁ : Program σ₁ B₁ r₁} {p₂ : Program σ₂ B₂ r₂} {pc₁ pc₂ : ℕ}
    {s₁ s₁' : State ι₁ r₁} {s₂ : State ι₂ r₂}
    (ho : S.opOk o) (hat : AtRel pc₁ pc₂ S.dataRel s₁ s₂)
    (hpc₁ : p₁[pc₁]? = some (.op o)) (hp₂ : Contains p₂ pc₂ ((M.fOp o).assemble pc₂))
    (hs : step w₁ p₁ s₁ = .next s₁') (hok : S.peakOk (frontierOf s₁ ⊔ frontierOf s₁')) :
    GadgetData.StepTo w₂ S.c p₂ (S.peakMap (frontierOf s₁ ⊔ frontierOf s₁')) s₂
      (AtRel (pc₁ + 1) (pc₂ + (M.fOp o).size) S.dataRel s₁') := by
  obtain ⟨h1, h2, hr⟩ := hat
  simp only [step, h1, hpc₁] at hs
  cases hev : o.eval w₁ s₁.data with
  | none => simp [hev] at hs
  | some y₁ =>
    simp only [hev, Outcome.next.injEq] at hs
    subst hs
    obtain ⟨y₂, k, hk, hpos, hdy, hdr⟩ := detReach_of_exec_le (S.op_sound ho hr hev hok) hp₂
    refine ⟨⟨pc₂ + (M.fOp o).size, y₂⟩, k, hpos (S.op_size_pos ho), hk, ?_, rfl, rfl, hdy⟩
    rwa [show s₂ = ⟨pc₂, s₂.data⟩ from State.ext h2 rfl]

private theorem inBlock_det_step [DecidableEq ι₁] [DecidableEq ι₂] {w₁ w₂ : ℕ}
    {M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂} (S : M.Sound w₁ w₂)
    {p₁ : Program σ₁ B₁ r₁} {p₂ : Program σ₂ B₂ r₂}
    {code : Code σ₁ B₁ r₁} {pc₁ pc₂ : ℕ} {s₁ s₁' : State ι₁ r₁} {s₂ : State ι₂ r₂}
    (hop : ∀ o, Atom.op o ∈ code.ops → S.opOk o)
    (hp₁ : Contains p₁ pc₁ (code.assemble pc₁))
    (hp₂ : Contains p₂ pc₂ (((toGadgetData S).comp code).assemble pc₂))
    (hrel : (toGadgetData S).inBlock code pc₁ pc₂ s₁ s₂)
    (hs : step w₁ p₁ s₁ = .next s₁') (hok : S.peakOk (frontierOf s₁ ⊔ frontierOf s₁')) :
    GadgetData.StepTo w₂ S.c p₂ (S.peakMap (frontierOf s₁ ⊔ frontierOf s₁')) s₂
      ((toGadgetData S).inOrExit code pc₁ pc₂ s₁') := by
  induction code generalizing pc₁ pc₂ with
  | skip => exact hrel.elim
  | op a =>
    cases a with
    | rand _ _ => simp [step, hrel.1, hp₁.head, Atom.toInstr] at hs
    | op o =>
      have hfOp := (toGadgetData_comp S).2.2
      exact GadgetData.stepTo_mono (det_op S (hop o (by simp)) hrel hp₁.head
        (by simpa only [GadgetData.comp, compileCode, hfOp] using hp₂) hs hok)
        fun _ ⟨a, b, d⟩ => Or.inr ⟨a, by simpa [GadgetData.comp, compileCode, hfOp] using b, d⟩
  | seq _ c₂ ih₁ ih₂ =>
    rcases hrel with h | h
    · exact GadgetData.stepTo_mono (ih₁ (fun o ho => hop o (by simp [ho])) hp₁.append_left
        hp₂.append_left h) fun _ h' =>
        h'.elim (Or.inl ∘ Or.inl) (GadgetData.inOrExit_seq_right ∘ GadgetData.inOrExit_entry c₂)
    · exact GadgetData.stepTo_mono (ih₂ (fun o ho => hop o (by simp [ho]))
        (contains_seq_right hp₁) (contains_seq_right hp₂) h) fun _ => GadgetData.inOrExit_seq_right
  | branch _ _ _ ihp ihn =>
    have hbr₂ := contains_seq_right hp₂
    rcases hrel with h | h | h | h
    · exact GadgetData.det_branch hp₁ hp₂ hs hok (Or.inl h)
    · exact GadgetData.stepTo_mono (ihn (fun o ho => hop o (by simp [ho]))
        hp₁.cons_tail.append_left (contains_seq_right hbr₂.cons_tail.append_left) h) fun _ h' =>
        h'.elim (fun x => Or.inl (Or.inr (Or.inl x))) (fun x => Or.inl (Or.inr (Or.inr (Or.inl x))))
    · exact GadgetData.det_branch hp₁ hp₂ hs hok (Or.inr h)
    · exact GadgetData.stepTo_mono (ihp (fun o ho => hop o (by simp [ho]))
        (contains_branch_pos hp₁) (contains_seq_right (contains_branch_pos hbr₂)) h)
        fun _ => GadgetData.inOrExit_branch_pos
  | loop _ _ ih =>
    have hlp := (contains_seq_right hp₂).append_left
    have hlb := contains_seq_right (contains_loop_body hlp)
    rcases hrel with h | h | h | h | h
    · exact GadgetData.det_loop_head hp₁ hp₂ hs hok (Or.inl (Or.inl h))
    · exact GadgetData.det_loop_head hp₁ hp₂ hs hok (Or.inl (Or.inr h))
    · exact GadgetData.det_loop_head hp₁ hp₂ hs hok (Or.inr h)
    · exact GadgetData.stepTo_mono (ih hop (contains_loop_body hp₁) hlb.append_left h)
        fun _ h' => Or.inl (Or.inr (Or.inr (Or.inr h')))
    · have hj₂ := contains_loop_back hlp
      simp only [Cslib.Program.Code.size, ← Nat.add_assoc] at hj₂
      exact GadgetData.stepTo_mono ((toGadgetData S).back_jump h (contains_loop_back hp₁)
        (contains_seq_right hlb) hj₂ hs hok) fun _ x => Or.inl (Or.inr (Or.inl x))
  | loopUntil _ _ ih =>
    have hlp := (contains_seq_right hp₂).append_left
    have hlb := contains_seq_right hlp.cons_tail.append_left
    rcases hrel with h | h | h | h
    · exact GadgetData.det_loopUntil_head hp₁ hp₂ hs hok (Or.inl h)
    · exact GadgetData.det_loopUntil_head hp₁ hp₂ hs hok (Or.inr h)
    · exact GadgetData.stepTo_mono (ih hop hp₁.cons_tail.append_left hlb.append_left h)
        fun _ h' => Or.inl (Or.inr (Or.inr h'))
    · have hj₂ := contains_loopUntil_back hlp
      simp only [Cslib.Program.Code.size, ← Nat.add_assoc] at hj₂
      exact GadgetData.stepTo_mono ((toGadgetData S).back_jump h (contains_loopUntil_back hp₁)
        (contains_seq_right hlb) hj₂ hs hok) fun _ x => Or.inl (Or.inr (Or.inl x))

end Gadget

namespace Sound

section StructuredSim

variable {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁] [DecidableEq ι₂]
  {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ w₁ w₂ : ℕ}
  {M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂} (S : M.Sound w₁ w₂)
  {code : Code σ₁ B₁ r₁} {p₂ : Program σ₂ B₂ r₂} {pc₂ : ℕ}

/-- Abstract block-level simulation relation linking states of `code.program` to states of a flat
target program containing `(M.compileCode code).assemble pc₂` at `pc₂`. Used as `Rel` in
`toSubprogSim` and `toSubprogSimDet`; introduce entry pairs with `blockRel_entry`. -/
def BlockRel (code : Code σ₁ B₁ r₁) (pc₂ : ℕ) (s₁ : State ι₁ r₁) (s₂ : State ι₂ r₂) : Prop :=
  (toGadgetData S).inOrExit code 0 pc₂ s₁ s₂

/-- Establish `BlockRel` at block entry `⟨0, x₁⟩` and `⟨pc₂, x₂⟩` from `S.dataRel x₁ x₂`. -/
theorem blockRel_entry {x₁ : Data ι₁ r₁} {x₂ : Data ι₂ r₂} (hdata : S.dataRel x₁ x₂) :
    S.BlockRel code pc₂ ⟨0, x₁⟩ ⟨pc₂, x₂⟩ :=
  GadgetData.inOrExit_entry code ⟨rfl, rfl, hdata⟩

private theorem contains_comp (hp₂ : Contains p₂ pc₂ ((M.compileCode code).assemble pc₂)) :
    Contains p₂ pc₂ (((toGadgetData S).comp code).assemble pc₂) := by
  rwa [(toGadgetData_comp S).1, M.assemble_compileCode_asGadget]

private theorem blockRel_frontier_le {s₁ : State ι₁ r₁} {s₂ : State ι₂ r₂}
    (h : S.BlockRel code pc₂ s₁ s₂) : frontierOf s₂ ≤ S.peakMap (frontierOf s₁) :=
  h.elim GadgetData.inBlock_frontier_le fun ⟨_, _, hr⟩ => S.frontier_le hr

private theorem blockRel_det_step (hp₂ : Contains p₂ pc₂ ((M.compileCode code).assemble pc₂))
    (hop : ∀ o, Atom.op o ∈ code.ops → S.opOk o)
    {s₁ s₁' : State ι₁ r₁} {s₂ : State ι₂ r₂}
    (hrel : S.BlockRel code pc₂ s₁ s₂) (hs : step w₁ code.program s₁ = .next s₁')
    (hok : S.peakOk (frontierOf s₁ ⊔ frontierOf s₁')) :
    GadgetData.StepTo w₂ S.c p₂ (S.peakMap (frontierOf s₁ ⊔ frontierOf s₁')) s₂
      (S.BlockRel code pc₂ s₁') := by
  rcases hrel with hin | ⟨h1, _, _⟩
  · exact inBlock_det_step S hop ⟨[], [.halt], rfl, rfl⟩ (S.contains_comp hp₂) hin hs hok
  · simp [step, Code.program, h1] at hs

private theorem blockRel_exit_step {s₁ : State ι₁ r₁} {s₂ : State ι₂ r₂}
    {fin₁ : AddressSpaceStore ι₁}
    (hrel : S.BlockRel code pc₂ s₁ s₂) (hs : step w₁ code.program s₁ = .halt fin₁) :
    ∃ y₂ k, k ≤ 0 ∧ DetReach w₂ p₂ (S.peakMap (frontierOf s₁)) s₂
      ⟨pc₂ + (M.compileCode code).size, y₂⟩ k ∧ S.dataRel s₁.data y₂ := by
  obtain ⟨hpc, _⟩ := step_eq_halt_iff.mp hs
  rcases hrel with hin | ⟨_, h2, hr⟩
  · have hlt : s₁.pc < (code.assemble 0).length := by
      simpa only [Nat.zero_add, Code.length_assemble] using GadgetData.inBlock_pc_lt hin
    rw [Code.program, List.getElem?_append_left hlt] at hpc
    exact (halt_not_mem_assemble code 0 .halt (List.mem_of_getElem? hpc) rfl).elim
  · have hsz : ((toGadgetData S).comp code).size = (M.compileCode code).size := by
      simpa only [Code.length_assemble, (toGadgetData_comp S).1] using
        congrArg List.length (M.assemble_compileCode_asGadget code 0)
    rw [hsz] at h2
    refine ⟨s₂.data, 0, le_rfl, ?_, hr⟩
    rw [show s₂ = ⟨pc₂ + (M.compileCode code).size, s₂.data⟩ from State.ext h2 rfl]
    exact .refl (S.frontier_le hr)

/-- Invert `BlockRel` at a source `Instr.rand` instruction, exposing `S.dataRel`, the assembled
`M.fRand` gadget at `s₂.pc`, membership `Atom.rand dst src ∈ code.ops`, and the fall-through
continuation back into `BlockRel`. -/
theorem blockRel_at_rand (hp₂ : Contains p₂ pc₂ ((M.compileCode code).assemble pc₂))
    {s₁ : State ι₁ r₁} {s₂ : State ι₂ r₂} {dst src : Fin r₁}
    (hrel : S.BlockRel code pc₂ s₁ s₂) (hpc : code.program[s₁.pc]? = some (.rand dst src)) :
    S.dataRel s₁.data s₂.data ∧ Contains p₂ s₂.pc ((M.fRand dst src).assemble s₂.pc) ∧
      Atom.rand dst src ∈ code.ops ∧
      ∀ y₁ y₂, S.dataRel y₁ y₂ →
        S.BlockRel code pc₂ ⟨s₁.pc + 1, y₁⟩ ⟨s₂.pc + (M.fRand dst src).size, y₂⟩ := by
  rcases hrel with hin | ⟨h1, _, _⟩
  · dsimp only [BlockRel]
    simpa only [(toGadgetData_comp S).2.1] using
      GadgetData.inBlock_at_rand (pc₁ := 0) ⟨[], [.halt], rfl, rfl⟩ (S.contains_comp hp₂) hin hpc
  · simp [Code.program, h1] at hpc

/-- Build a `SubprogSim` (with `cExit = 0` and `ExitRel = S.dataRel`) simulating `code.program` by
any flat target program `p₂` containing `(M.compileCode code).assemble pc₂` at `pc₂`. Requires
`S.randOk` only when `code.ops` contains `Atom.rand`. -/
@[expose] def toSubprogSim (hp₂ : Contains p₂ pc₂ ((M.compileCode code).assemble pc₂))
    (hop : ∀ o, Atom.op o ∈ code.ops → S.opOk o)
    (hrand : ∀ d s, Atom.rand d s ∈ code.ops → S.randOk) :
    SubprogSim w₁ w₂ code.program p₂ (pc₂ + (M.compileCode code).size) :=
  { S with
    Rel := S.BlockRel code pc₂
    frontier_le := by exact S.blockRel_frontier_le
    det_step := by exact S.blockRel_det_step hp₂ hop
    rand_step := fun hrel hpc hfit hok => by
      obtain ⟨hd, hc, hm, hk⟩ := S.blockRel_at_rand hp₂ hrel hpc
      refine (S.rand_sound (hrand _ _ hm) hd hfit hok hc).mono le_rfl le_rfl
        fun _ s₂' ⟨hpe, hdj⟩ => ?_
      rw [show s₂' = ⟨_, s₂'.data⟩ from State.ext hpe rfl]
      exact hk _ _ hdj
    cExit := 0
    ExitRel := S.dataRel
    exit_step := fun hrel hs _ => by exact S.blockRel_exit_step hrel hs }

/-- `toSubprogSim` satisfies `StepSimCore.IsSingleRand` whenever `M` satisfies `SingleRand`. -/
theorem toSubprogSim_isSingleRand (hp₂ : Contains p₂ pc₂ ((M.compileCode code).assemble pc₂))
    (hop : ∀ o, Atom.op o ∈ code.ops → S.opOk o)
    (hrand : ∀ d s, Atom.rand d s ∈ code.ops → S.randOk)
    (hsr : M.SingleRand w₁ w₂ S.dataRel S.peakOk S.peakMap S.c) :
    (S.toSubprogSim hp₂ hop hrand).IsSingleRand := by
  intro s₁ s₂ dst src hrel hpc hfit hok
  obtain ⟨hd, hc, _, hk⟩ := S.blockRel_at_rand hp₂ hrel hpc
  obtain ⟨s₂a, ka, dst', src', hpre, hpc', hb, hfit', hpost⟩ := hsr hd hfit hok hc
  refine ⟨s₂a, ka, dst', src', hpre, hpc', hb, hfit', fun j => ?_⟩
  obtain ⟨y₂, kb, hkb, hdr, hdj⟩ := hpost j
  exact ⟨⟨s₂.pc + (M.fRand dst src).size, y₂⟩, kb, hkb, hdr, hk _ _ hdj⟩

/-- Build a strict (`q = 0`, `cExit = 0`, `ExitRel = S.dataRel`) `SubprogSim` for deterministically
halting runs of `code.program` without requiring `S.randOk`. Intersecting `BlockRel` with
deterministic halting discharges `rand_step` vacuously, allowing placeholder `fRand` gadgets even
when `code` contains an unreached `Atom.rand` in an untaken branch. -/
@[expose] def toSubprogSimDet (hp₂ : Contains p₂ pc₂ ((M.compileCode code).assemble pc₂))
    (hop : ∀ o, Atom.op o ∈ code.ops → S.opOk o) :
    SubprogSim w₁ w₂ code.program p₂ (pc₂ + (M.compileCode code).size) :=
  { S with
    Rel s₁ s₂ := S.BlockRel code pc₂ s₁ s₂ ∧ ∃ T, Halts w₁ code.program s₁ (fun _ => True) T
    q := 0
    q_lt_one := zero_lt_one
    frontier_le := fun h => by exact S.blockRel_frontier_le h.1
    det_step := fun ⟨hrel, T, hh⟩ hs hok => by
      obtain ⟨s₂', k, hk1, hk2, hdr, hrel'⟩ := S.blockRel_det_step hp₂ hop hrel hs hok
      cases T with
      | zero => cases hh
      | succ T =>
        rcases hh.step_cases with ⟨hhalt, _⟩ | ⟨_, hs', hrest⟩
        · simp [hs] at hhalt
        · cases Outcome.next.inj (hs.symm.trans hs')
          exact ⟨s₂', k, hk1, hk2, hdr, hrel', T, hrest⟩
    rand_step := fun ⟨_, _, hh⟩ hpc _ _ => by cases hh <;> simp_all
    cExit := 0
    ExitRel := S.dataRel
    exit_step := fun ⟨hrel, _⟩ hs _ => by exact S.blockRel_exit_step hrel hs }

/-- Lift a deterministic `CodeExecPeak` derivation of `code` through `M.compileCode` into a
`DetReach` trace in any enclosing program `p₂`, preserving `S.dataRel` and bounding steps by
`S.c * T`. Routes through `toSubprogSimDet`, so `S.randOk` is not required. -/
theorem compileCode_detReach (hp₂ : Contains p₂ pc₂ ((M.compileCode code).assemble pc₂))
    (hop : ∀ o, Atom.op o ∈ code.ops → S.opOk o)
    {T : ℕ} {x₁ : Data ι₁ r₁} {x₂ : Data ι₂ r₂} {post : Data ι₁ r₁ → (ι₁ → ℕ) → Prop}
    (hrel : S.dataRel x₁ x₂) (hexec : CodeExecPeak w₁ code x₁ post T)
    (hok : ∀ y₁ pk₁, post y₁ pk₁ → S.peakOk pk₁) :
    ∃ y₁ y₂ pk₁ k, k ≤ S.c * T ∧ post y₁ pk₁ ∧ S.dataRel y₁ y₂ ∧
      DetReach w₂ p₂ (S.peakMap pk₁) ⟨pc₂, x₂⟩ ⟨pc₂ + (M.compileCode code).size, y₂⟩ k := by
  obtain ⟨y₁, pk₁, k₁, hk₁, _, hpost, hdr₁⟩ :=
    DetReach.of_codeExecPeak (p := code.program) (pc := 0) hexec ⟨[], [.halt], rfl, rfl⟩
  rw [Nat.zero_add] at hdr₁
  let sub := S.toSubprogSimDet hp₂ hop
  have hentry : sub.Rel ⟨0, x₁⟩ ⟨pc₂, x₂⟩ :=
    ⟨S.blockRel_entry hrel, T + 1, hexec.program_halts.mono (fun _ _ _ => trivial) le_rfl⟩
  have hpkOk : sub.peakOk pk₁ := hok y₁ pk₁ hpost
  obtain ⟨s₂', k₂, _, hk₂, hdr₂, hrel'⟩ := sub.toStepSimCore.lift_detReach hdr₁ hentry hpkOk
  have hhalt : step w₁ code.program ⟨code.size, y₁⟩ = .halt y₁.addressSpaces := by
    simp [step, Code.program]
  obtain ⟨y₂, k₃, hk₃, hdr₃, hexit⟩ :=
    sub.exit_step hrel' hhalt (sub.peakOk_anti hdr₁.frontier_le_end hpkOk)
  have hk₃0 : k₃ = 0 := Nat.le_zero.mp hk₃
  refine ⟨y₁, y₂, pk₁, k₂ + k₃, ?_, hpost, hexit,
    hdr₂.trans (hdr₃.mono_peak (sub.peakMap_mono hdr₁.frontier_le_end))⟩
  rw [hk₃0, Nat.add_zero]
  exact hk₂.trans (Nat.mul_le_mul_left S.c hk₁)

end StructuredSim

/-! ## Flat-program simulation -/

section FlatSim

variable {ι₁ : Type u₁} {ι₂ : Type u₂} [DecidableEq ι₁] [DecidableEq ι₂]
  {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂} {B₁ B₂ : Basis} {r₁ r₂ w₁ w₂ : ℕ}
  {M : CodeMacro σ₁ B₁ r₁ σ₂ B₂ r₂} (S : M.Sound w₁ w₂)
  {p₁ : Program σ₁ B₁ r₁} {p₂ : Program σ₂ B₂ r₂} {basePc exitPc : ℕ}

private theorem compileProg_det_step (hp₂ : Contains p₂ basePc (M.compileProg basePc exitPc p₁))
    (hop : ∀ o, Instr.op o ∈ p₁ → S.opOk o)
    (hbranch : ∀ cd tgt, Instr.branch cd tgt ∈ p₁ → S.condSound.ProgBranchOk)
    {s₁ s₁' : State ι₁ r₁} {s₂ : State ι₂ r₂}
    (hrel : s₂.pc = basePc + M.offsetAt p₁ s₁.pc ∧ S.dataRel s₁.data s₂.data)
    (hs : step w₁ p₁ s₁ = .next s₁') (hok : S.peakOk (frontierOf s₁ ⊔ frontierOf s₁')) :
    GadgetData.StepTo w₂ S.c p₂ (S.peakMap (frontierOf s₁ ⊔ frontierOf s₁')) s₂
      (fun s₂' => s₂'.pc = basePc + M.offsetAt p₁ s₁'.pc ∧ S.dataRel s₁'.data s₂'.data) := by
  obtain ⟨h2, hr⟩ := hrel
  rcases hpc : p₁[s₁.pc]? with _ | (o | tgt | ⟨cd, tgt⟩ | _ | _) <;> simp only [step, hpc] at hs
  all_goals try contradiction
  · exact GadgetData.stepTo_mono (det_op S (hop o (List.mem_of_getElem? hpc)) ⟨rfl, h2, hr⟩ hpc
      (M.contains_compileProg_slot hp₂ hpc) (by simpa only [step, hpc] using hs) hok)
      fun _ ⟨a, b, d⟩ => ⟨by simp [a, b, M.offsetAt_succ hpc, instrWidth, Nat.add_assoc], d⟩
  · cases hs
    rw [frontierOf_sup_mk]
    have hslot := (M.contains_compileProg_slot hp₂ hpc).head
    exact ⟨⟨basePc + M.offsetAt p₁ tgt, s₂.data⟩, 1, le_rfl, S.c_pos,
      detReach_single (S.frontier_le hr) (by simp [step, h2, hslot]) (S.frontier_le hr), rfl, hr⟩
  · cases hs
    rw [frontierOf_sup_mk] at hok ⊢
    have hslot := M.contains_compileProg_slot hp₂ hpc
    have hnext := M.offsetAt_succ hpc
    rcases M with ⟨fOp, fRand, _⟩
    rcases S with ⟨dR, oOk, rOk, pOk, pAnti, pMap, pMono, c, c_pos, q, qLt, hfr, oSz, oSnd, rSnd,
      cs⟩
    cases cs with
    | @direct test hiff =>
      have hcd := hiff (cd := cd) hr
      refine ⟨⟨if cd.Holds ⟨s₁.data.regs, fun _ => 0⟩ then
            basePc + (⟨fOp, fRand, .direct test⟩ : CodeMacro ..).offsetAt p₁ tgt
          else s₂.pc + 1, s₂.data⟩, 1, le_rfl, c_pos,
        detReach_single (hfr hr) (by simp [step, h2, hslot.head, hcd]) (hfr hr), ?_, hr⟩
      split_ifs <;> simp [h2, hnext, instrWidth, Nat.add_assoc]
    | @gadget pre test post cr tp tq hle hpre hiff hpost =>
      let G : GadgetData σ₁ B₁ r₁ σ₂ B₂ r₂ w₂ dR pOk pMap c :=
        toGadgetData (M := ⟨fOp, fRand, .gadget pre test post⟩)
          ⟨dR, oOk, rOk, pOk, pAnti, pMap, pMono, c, c_pos, q, qLt, hfr, oSz, oSnd, rSnd,
            .gadget cr tp tq hle hpre hiff hpost⟩
      have hbrOk : tp + 1 + tq + 1 ≤ c := hbranch cd tgt (List.mem_of_getElem? hpc)
      have h1 := hslot.append_right
      rw [Code.length_assemble] at h1
      have h3 := h1.cons_tail.append_right
      rw [Code.length_assemble] at h3
      have h5 := h3.cons_tail.append_right
      rw [Code.length_assemble] at h5
      obtain ⟨y₂, k₁, hk₁, hcr, hdr₁⟩ := G.enter_cond hslot.append_left hok (Or.inl ⟨rfl, h2, hr⟩)
      by_cases hcd : cd.Holds ⟨s₁.data.regs, fun _ => 0⟩
      · obtain ⟨z₂, k, hk1, hk2, hdz, hdr⟩ := G.branch_post hdr₁ hk₁ hcr hok h1.head
          (ite_eq_left ((G.cond_iff hcr).mpr hcd)) h3.cons_tail.append_left
        exact ⟨_, k + 1, by omega, (Nat.add_le_add_right hk2 1).trans hbrOk,
          hdr.trans (detReach_jump (hfr hdz) h5.head), by simp [hcd], hdz⟩
      · obtain ⟨z₂, k, hk1, hk2, hdz, hdr⟩ := G.branch_post hdr₁ hk₁ hcr hok h1.head
          (ite_eq_right (mt (G.cond_iff hcr).mp hcd)) h1.cons_tail.append_left
        refine ⟨_, k + 1, by omega, (Nat.add_le_add_right hk2 1).trans hbrOk,
          hdr.trans (detReach_jump (hfr hdz) h3.head), ?_, hdz⟩
        simp only [hcd, ↓reduceIte, hnext, instrWidth]
        omega

/-- Build a `SubprogSim` (with `cExit = 1` and `ExitRel = S.dataRel`) simulating flat program `p₁`
by any flat target program `p₂` containing `M.compileProg basePc exitPc p₁` at `basePc`. Requires
`S.randOk` only when `p₁` contains `Instr.rand`, and `S.condSound.ProgBranchOk` only when `p₁`
contains `Instr.branch`. -/
@[expose] def toSubprogSimProg (hp₂ : Contains p₂ basePc (M.compileProg basePc exitPc p₁))
    (hop : ∀ o, Instr.op o ∈ p₁ → S.opOk o)
    (hrand : ∀ d s, Instr.rand d s ∈ p₁ → S.randOk)
    (hbranch : ∀ cd tgt, Instr.branch cd tgt ∈ p₁ → S.condSound.ProgBranchOk) :
    SubprogSim w₁ w₂ p₁ p₂ exitPc :=
  { S with
    Rel s₁ s₂ := s₂.pc = basePc + M.offsetAt p₁ s₁.pc ∧ S.dataRel s₁.data s₂.data
    frontier_le := fun h => S.frontier_le h.2
    det_step := by exact S.compileProg_det_step hp₂ hop hbranch
    rand_step := fun ⟨h2, hr⟩ hpc hfit hok => by
      have hslot := M.contains_compileProg_slot hp₂ hpc
      refine (S.rand_sound (hrand _ _ (List.mem_of_getElem? hpc)) hr hfit hok
        (h2 ▸ hslot)).mono le_rfl le_rfl fun _ s₂' ⟨hpe, hdj⟩ =>
          ⟨by simp [hpe, h2, M.offsetAt_succ hpc, instrWidth, Nat.add_assoc], hdj⟩
    cExit := 1
    ExitRel := S.dataRel
    exit_step := fun ⟨h2, hr⟩ hs _ => by
      obtain ⟨hpc, _⟩ := step_eq_halt_iff.mp hs
      have hslot := (M.contains_compileProg_slot hp₂ hpc).head
      exact ⟨_, 1, le_rfl,
        detReach_single (S.frontier_le hr) (by simp [step, h2, hslot]) (S.frontier_le hr), hr⟩ }

/-- `toSubprogSimProg` satisfies `StepSimCore.IsSingleRand` whenever `M` satisfies `SingleRand`. -/
theorem toSubprogSimProg_isSingleRand (hp₂ : Contains p₂ basePc (M.compileProg basePc exitPc p₁))
    (hop : ∀ o, Instr.op o ∈ p₁ → S.opOk o)
    (hrand : ∀ d s, Instr.rand d s ∈ p₁ → S.randOk)
    (hbranch : ∀ cd tgt, Instr.branch cd tgt ∈ p₁ → S.condSound.ProgBranchOk)
    (hsr : M.SingleRand w₁ w₂ S.dataRel S.peakOk S.peakMap S.c) :
    (S.toSubprogSimProg hp₂ hop hrand hbranch).IsSingleRand := by
  rintro s₁ s₂ dst src ⟨h2, hr⟩ hpc hfit hok
  obtain ⟨s₂a, ka, dst', src', hpre, hpc', hb, hfit', hpost⟩ :=
    hsr hr hfit hok (h2 ▸ M.contains_compileProg_slot hp₂ hpc)
  refine ⟨s₂a, ka, dst', src', hpre, hpc', hb, hfit', fun j => ?_⟩
  obtain ⟨y₂, kb, hkb, hdr, hdj⟩ := hpost j
  exact ⟨⟨s₂.pc + (M.fRand dst src).size, y₂⟩, kb, hkb, hdr,
    by simp [h2, M.offsetAt_succ hpc, instrWidth, Nat.add_assoc], hdj⟩

end FlatSim

end Sound

end CodeMacro

/-! ## Non-vacuity witnesses -/

section Examples

private abbrev exSig : AddressSpaceSig Unit := fun _ => .readWrite .full

private def exDirectMacro : CodeMacro exSig Basis.standard 1 exSig Basis.standard 1 :=
  ⟨fun o => .seq (.op o) (.op (.copy 0 0)), Code.rand, .direct id⟩

private theorem exDirect_singleRand :
    exDirectMacro.SingleRand 4 4 Eq (fun _ => True) id 2 := by
  rintro dst src x₁ _ _ pc₂ rfl hfit _ hp
  exact ⟨⟨pc₂, x₁⟩, 0, dst, src, .refl le_rfl, hp.head, rfl, hfit,
    fun j => ⟨x₁.set dst j.val, 0, by decide, .refl le_rfl, rfl⟩⟩

private def exDirectSound : exDirectMacro.Sound 4 4 :=
  { dataRel := Eq, opOk := fun _ => True, randOk := True
    peakOk := fun _ => True, peakOk_anti := fun _ _ => trivial
    peakMap := id, peakMap_mono := monotone_id, c := 2, c_pos := by decide
    q := 0, q_lt_one := zero_lt_one, frontier_le := fun h => h ▸ le_rfl
    op_size_pos := fun _ => Nat.succ_pos 1
    op_sound := fun {_ x₁ y₁ _} _ hr hev _ => by
      subst hr
      refine CodeExecPeak.seq (n₁ := 1) (n₂ := 1)
        (mid := fun z pk => z = y₁ ∧ pk ≤ fun t =>
          max (x₁.addressSpaces t).frontier (y₁.addressSpaces t).frontier)
        (.op hev ⟨rfl, le_rfl⟩) ?_
      rintro _ _ ⟨rfl, hpk⟩
      exact .op rfl ⟨Data.ext (Function.update_eq_self 0 _).symm rfl,
        fun t => max_le (hpk t) (max_le (le_max_right _ _) (le_max_right _ _))⟩
    rand_sound := fun _ => exDirect_singleRand.geomExec
    condSound := .direct fun h => h ▸ Iff.rfl }

private example :
    let st : AddressSpaceStore Unit := fun _ => AddressSpace.empty 4
    let code : Code exSig Basis.standard 1 := .seq (.op (.grow 0 () rfl)) (.rand 0 0)
    let p_code : Program exSig Basis.standard 1 := (exDirectMacro.compileCode code).program
    let p₁ : Program exSig Basis.standard 1 := [.op (.grow 0 () rfl), .halt]
    let p₂ : Program exSig Basis.standard 1 := exDirectMacro.compileProg 0 3 p₁ ++ [.halt]
    (∃ S₂ : SubprogSim 4 4 code.program p_code (0 + (exDirectMacro.compileCode code).size),
      S₂.IsSingleRand ∧ S₂.Rel (.init st) (.init st)) ∧
    (∃ Sp : SubprogSim 4 4 p₁ p₂ 3, Sp.IsSingleRand ∧
      HaltsPeak 4 p₂ (.init st) (fun fin pk => (fin ()).frontier = 1 ∧ pk () ≤ 1) 4) := by
  intro st code p_code p₁ p₂
  have hpc : Contains p_code 0 ((exDirectMacro.compileCode code).assemble 0) :=
    ⟨[], [.halt], rfl, rfl⟩
  let S₂ := exDirectSound.toSubprogSim hpc (fun _ _ => trivial) (fun _ _ _ => trivial)
  refine ⟨⟨S₂, exDirectSound.toSubprogSim_isSingleRand hpc (fun _ _ => trivial)
      (fun _ _ _ => trivial) exDirect_singleRand, exDirectSound.blockRel_entry rfl⟩, ?_⟩
  have hp₂ : Contains p₂ 0 (exDirectMacro.compileProg 0 3 p₁) := ⟨[], [.halt], rfl, rfl⟩
  let Sp := exDirectSound.toSubprogSimProg hp₂ (fun _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ _ => trivial)
  have hgrow : (Op.grow (σ := exSig) (B := Basis.standard) (r := 1) 0 () rfl).eval 4
      (Data.init st) =
      some ⟨Function.update (fun _ => 0) 0 0,
        Function.update st () ⟨4, 1, Function.update (fun _ => 0) 0 0⟩⟩ := by
    simp [Op.eval, Data.init, st, AddressSpace.empty, AddressSpace.push?,
      Data.setAddressSpace, Data.set, Fits]
  have hh₁ : HaltsPeak 4 p₁ (.init st)
      (fun fin pk => (fin ()).frontier = 1 ∧ pk () ≤ 1) (1 + 1) :=
    .op rfl hgrow (.halt rfl ⟨by simp, by simp [st, State.init, Data.init, AddressSpace.empty]⟩)
  refine ⟨Sp, exDirectSound.toSubprogSimProg_isSingleRand hp₂ (fun _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) exDirect_singleRand,
    Sp.haltsPeak_cont (T_cont := 1) ⟨rfl, rfl⟩ hh₁ (fun _ _ _ => trivial) ?_⟩
  rintro _ _ _ _ ⟨hfr, hpk⟩ rfl _ _ hsub
  exact .halt rfl ⟨hfr, max_le (c := 1) ((hsub ()).trans hpk) hfr.le⟩

private def exGadgetOpOk : Op exSig Basis.standard 2 → Prop
  | .const _ _ | .grow _ _ _ => True
  | _ => False

private def exGadgetOp : Op exSig Basis.standard 2 → Code exSig Basis.standard 3
  | .const d v => .op (.const d.castSucc v)
  | .grow d t ht => .op (.grow d.castSucc t ht)
  | _ => .skip

private def exGadgetMacro : CodeMacro exSig Basis.standard 2 exSig Basis.standard 3 :=
  ⟨exGadgetOp, fun _ _ => .skip, .gadget
    (fun | .eq i _ | .lt i _ => .op (.copy 2 i.castSucc))
    (fun | .eq _ j => .eq 2 j.castSucc | .lt _ j => .lt 2 j.castSucc)
    (.op (.const 2 0))⟩

private abbrev exGadgetRel (x₁ : Data Unit 2) (x₂ : Data Unit 3) : Prop :=
  (∀ i : Fin 2, x₂.regs i.castSucc = x₁.regs i) ∧ x₂.regs 2 = 0 ∧
    x₂.addressSpaces = x₁.addressSpaces

private def exGadgetSound (c : ℕ) (hc : 3 ≤ c) : exGadgetMacro.Sound 4 4 :=
  { dataRel := exGadgetRel, opOk := exGadgetOpOk, randOk := False
    peakOk := fun _ => True, peakOk_anti := fun _ _ => trivial
    peakMap := id, peakMap_mono := monotone_id, c := c, c_pos := by omega
    q := 0, q_lt_one := zero_lt_one
    frontier_le := fun ⟨_, _, has⟩ t => by simp [has]
    op_size_pos := fun {o} ho => by
      cases o with
      | const _ _ | grow _ _ _ => exact Nat.succ_pos 0
      | _ => exact ho.elim
    op_sound := fun {o x₁ y₁ x₂} ho ⟨hr, h2, has⟩ hev _ => by
      have hset (d : Fin 2) (v : ℕ) (as₁ as₂ : AddressSpaceStore Unit) (has' : as₂ = as₁) :
          exGadgetRel ⟨Function.update x₁.regs d v, as₁⟩
            ⟨Function.update x₂.regs d.castSucc v, as₂⟩ :=
        ⟨fun i => by
          by_cases hi : i = d <;> simp [hi, Fin.castSucc_inj, hr],
          (Function.update_of_ne (Fin.castSucc_ne_last d).symm v _).trans h2, has'⟩
      cases o with
      | const d v =>
        obtain ⟨hfit, rfl⟩ := Data.put_eq_some.mp hev
        dsimp only [exGadgetMacro, exGadgetOp]
        exact (CodeExecPeak.op (o := Op.const (σ := exSig) (B := Basis.standard) d.castSucc v)
          (Data.put_eq_some.mpr ⟨hfit, rfl⟩)
          ⟨hset d v _ _ has, fun t => by simp [Data.set, has]⟩).mono
          (fun _ _ h => h) (by omega)
      | grow d t ht =>
        obtain ⟨hfit, bank, hp, rfl⟩ := Op.eval_grow_eq_some.mp hev
        dsimp only [exGadgetMacro, exGadgetOp]
        have hev' : (Op.grow (σ := exSig) (B := Basis.standard) (r := 3) d.castSucc t ht).eval 4
            x₂ = some ((x₂.setAddressSpace t bank).set d.castSucc (x₁.addressSpaces t).frontier) :=
          Op.eval_grow_eq_some.mpr ⟨has ▸ hfit, bank, has ▸ hp, by rw [has]⟩
        exact (CodeExecPeak.op hev'
          ⟨hset d (x₁.addressSpaces t).frontier
              (Function.update x₁.addressSpaces t bank) (Function.update x₂.addressSpaces t bank)
              (congrArg (fun a => Function.update a t bank) has),
            fun s => by simp [Data.set, Data.setAddressSpace, has]⟩).mono
          (fun _ _ h => h) (by omega)
      | _ => exact ho.elim
    rand_sound := False.elim
    condSound := .gadget
      (fun cd x₁ x₂ => (∀ i : Fin 2, x₂.regs i.castSucc = x₁.regs i) ∧
        x₂.addressSpaces = x₁.addressSpaces ∧
        x₂.regs 2 = match cd with | .eq i _ | .lt i _ => x₁.regs i)
      1 1 hc
      (fun {cd _ _} ⟨hr, _, has⟩ _ => by
        cases cd <;> exact .op rfl ⟨⟨fun k =>
          (Function.update_of_ne (Fin.castSucc_ne_last k) _ _).trans (hr k), has,
          by simp [Data.set, hr]⟩, fun t => by simp [Data.set, has]⟩)
      (fun {cd _ _} ⟨hr, _, h2⟩ => by cases cd <;> simp [Cond.Holds, h2, hr])
      (fun ⟨hr, has, _⟩ _ => .op (Data.put_eq_some.mpr ⟨fits_zero 4, rfl⟩)
        ⟨⟨fun k => (Function.update_of_ne (Fin.castSucc_ne_last k) _ _).trans (hr k),
          by simp [Data.set], has⟩,
          fun t => by simp [Data.set, has]⟩) }

private example :
    let st : AddressSpaceStore Unit := fun _ => AddressSpace.empty 4
    let code : Code exSig Basis.standard 2 :=
      .branch (.eq 0 1)
        (.seq (.loop (.lt 0 1) .skip)
          (.seq (.loop (.eq 0 1) (.op (.const 0 1))) (.loopUntil (.lt 1 0) .skip)))
        (.rand 0 0)
    HaltsPeak 4 (exGadgetMacro.compileCode code).program (.init st)
      (fun fin pk => fin = st ∧ pk () = 0) (4 * 9 + 0 + 1) := by
  intro st code
  let x₀ : Data Unit 2 := .init st
  let x₁ : Data Unit 2 := x₀.set 0 1
  have h1 : CodeExecPeak (σ := exSig) (B := Basis.standard) 4 (.loop (.lt 0 1) .skip) x₀
      (fun y pk => y = x₀ ∧ pk = fun _ => 0) 2 :=
    .loop_exit (by simp [Cond.Holds, x₀, Data.init]) ⟨rfl, rfl⟩
  have h2 : CodeExecPeak (σ := exSig) (B := Basis.standard) 4
      (.loop (.eq 0 1) (.op (.const 0 1))) x₀ (fun y pk => y = x₁ ∧ pk = fun _ => 0) 5 :=
    CodeExecPeak.loop_iter (n₁ := 1) (n₂ := 2) (mid := fun y pk => y = x₁ ∧ pk = fun _ => 0)
      (by simp [Cond.Holds, x₀, Data.init])
      (.op (Data.put_eq_some.mpr ⟨by decide, rfl⟩) ⟨rfl, rfl⟩)
      (by
        rintro _ _ ⟨rfl, rfl⟩
        exact .loop_exit (by simp [Cond.Holds, x₁, x₀, Data.init, Data.set]) ⟨rfl, rfl⟩)
  have h3 : CodeExecPeak (σ := exSig) (B := Basis.standard) 4 (.loopUntil (.lt 1 0) .skip) x₁
      (fun y pk => y = x₁ ∧ pk = fun _ => 0) 1 :=
    .loopUntil_exit (by simp [Cond.Holds, x₁, x₀, Data.init, Data.set]) ⟨rfl, rfl⟩
  have hc : CodeExecPeak 4 code x₀ (fun y pk => y = x₁ ∧ pk = fun _ => 0) 9 := by
    refine .branch_pos (by simp [Cond.Holds, x₀, Data.init]) (h1.seq (n₂ := 6) ?_)
    rintro _ _ ⟨rfl, rfl⟩
    refine h2.seq (n₂ := 1) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact h3.mono (fun _ _ ⟨hy, hp⟩ => ⟨hy, funext fun _ => by simp [hp]⟩) le_rfl
  have hh := hc.program_halts
  let S := exGadgetSound 4 (by decide)
  have hop : ∀ o, Atom.op o ∈ code.ops → S.opOk o := fun o ho => by
    simp only [code, Cslib.Program.Code.ops, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, false_or, Atom.op.injEq, reduceCtorEq] at ho
    subst ho
    trivial
  have hp₂ : Contains (exGadgetMacro.compileCode code).program 0
      ((exGadgetMacro.compileCode code).assemble 0) := ⟨[], [.halt], rfl, rfl⟩
  refine (S.toSubprogSimDet hp₂ hop).haltsPeak_cont (T_cont := 1)
    ⟨S.blockRel_entry (x₁ := x₀) (x₂ := .init st) ⟨fun _ => rfl, rfl, rfl⟩,
      _, hh.mono (fun _ _ _ => trivial) le_rfl⟩
    hh (fun _ _ _ => trivial) ?_
  rintro _ y₂ _ _ ⟨_, hfin, rfl, rfl⟩ ⟨_, _, has⟩ _ _ hsub
  have has' : y₂.addressSpaces = st := has.trans hfin.symm
  have h0 : (y₂.addressSpaces ()).frontier = 0 := by simp [has', st, AddressSpace.empty]
  exact .halt (by simp [Code.program])
    ⟨has', Nat.eq_zero_of_le_zero (max_le (c := 0) (hsub ()) h0.le)⟩

private example :
    let st : AddressSpaceStore Unit := fun _ => AddressSpace.empty 4
    let p₁ : Program exSig Basis.standard 2 := [.branch (.eq 0 1) 2, .op (.grow 0 () rfl), .halt]
    let exitPc := (exGadgetMacro.compileProg 0 0 p₁).length
    let p₂ := exGadgetMacro.compileProg 0 exitPc p₁ ++ [.halt]
    HaltsPeak 4 p₂ (.init st) (fun fin _ => (fin ()).frontier = 0) (4 * 1 + 1 + 1) ∧
    HaltsPeak 4 p₂ ⟨0, ⟨![1, 0, 0], st⟩⟩ (fun fin _ => (fin ()).frontier = 1) (4 * 2 + 1 + 1) := by
  intro st p₁ exitPc p₂
  let S := exGadgetSound 4 (by decide)
  have hp₂ : Contains p₂ 0 (exGadgetMacro.compileProg 0 exitPc p₁) := ⟨[], [.halt], rfl, rfl⟩
  have hop : ∀ o, Instr.op o ∈ p₁ → S.opOk o := fun o ho => by
    simp only [p₁, List.mem_cons, List.not_mem_nil, or_false, false_or, Instr.op.injEq,
      reduceCtorEq] at ho
    subst ho
    trivial
  let sim := S.toSubprogSimProg hp₂ hop
    (fun d s hr => by simp [p₁] at hr) (fun _ _ _ => show 1 + 1 + 1 + 1 ≤ 4 by decide)
  have hhalt₂ : p₂[exitPc]? = some .halt := by simp [p₂, exitPc, CodeMacro.length_compileProg]
  have hrun {x₁ : Data Unit 2} {x₂ : Data Unit 3} {T n : ℕ} (hrel : exGadgetRel x₁ x₂)
      (hh : HaltsPeak 4 p₁ ⟨0, x₁⟩ (fun fin _ => (fin ()).frontier = n) (T + 1)) :
      HaltsPeak 4 p₂ ⟨0, x₂⟩ (fun fin _ => (fin ()).frontier = n) (4 * T + 1 + 1) := by
    refine sim.haltsPeak_cont (T_cont := 1) (s₁ := ⟨0, x₁⟩) ⟨rfl, hrel⟩ hh
      (fun _ _ _ => trivial) ?_
    rintro _ _ _ _ hfr ⟨_, _, has⟩ _ _ _
    exact .halt hhalt₂ ((congrArg (fun u => (u ()).frontier) has).trans hfr)
  refine ⟨hrun (x₁ := .init st) ⟨fun _ => rfl, rfl, rfl⟩ (.branch rfl (by
    simp only [Cond.Holds, Data.init, ↓reduceIte]
    exact .halt rfl rfl)), ?_⟩
  let x₁ : Data Unit 2 := ⟨![1, 0], st⟩
  have hgrow : (Op.grow (σ := exSig) (B := Basis.standard) (r := 2) 0 () rfl).eval 4 x₁ =
      some ⟨Function.update ![1, 0] 0 0,
        Function.update st () ⟨4, 1, Function.update (fun _ => 0) 0 0⟩⟩ := by
    simp [Op.eval, x₁, st, AddressSpace.empty, AddressSpace.push?,
      Data.setAddressSpace, Data.set, Fits]
  exact hrun (x₁ := x₁) ⟨fun i => by fin_cases i <;> rfl, rfl, rfl⟩
    (.branch rfl (by
      rw [ite_eq_right (by simp [Cond.Holds, x₁])]
      exact .op rfl hgrow (.halt rfl (by simp))))

private example :
    let st : AddressSpaceStore Unit := fun _ => AddressSpace.empty 4
    let code : Code exSig Basis.standard 2 := .loop (.eq 0 0) (.op (.const 0 0))
    let p₁ : Program exSig Basis.standard 2 := [.op (.const 0 1), .halt]
    let p_code := (exGadgetMacro.compileCode code).program
    let p₂ := exGadgetMacro.compileProg 0 (exGadgetMacro.compileProg 0 0 p₁).length p₁
    ¬ (exGadgetSound 3 le_rfl).condSound.ProgBranchOk ∧
    (∃ S₁ : SubprogSim 4 4 code.program p_code (0 + (exGadgetMacro.compileCode code).size),
      S₁.Rel (.init st) (.init st)) ∧
    (∃ Sp : SubprogSim 4 4 p₁ p₂ (exGadgetMacro.compileProg 0 0 p₁).length,
      Sp.Rel (.init st) (.init st)) := by
  intro st code p₁ p_code p₂
  let S := exGadgetSound 3 le_rfl
  have hnotBr : ¬ S.condSound.ProgBranchOk := show ¬ 1 + 1 + 1 + 1 ≤ 3 by decide
  have hopC : ∀ o, Atom.op o ∈ code.ops → S.opOk o := fun o ho => by
    simp only [code, Cslib.Program.Code.ops, List.mem_cons, List.not_mem_nil, or_false,
      Atom.op.injEq] at ho
    subst ho
    trivial
  have hopP : ∀ o, Instr.op o ∈ p₁ → S.opOk o := fun o ho => by
    simp only [p₁, List.mem_cons, List.not_mem_nil, or_false, Instr.op.injEq, reduceCtorEq] at ho
    subst ho
    trivial
  have hrel : exGadgetRel (Data.init st) (Data.init st) := ⟨fun _ => rfl, rfl, rfl⟩
  exact ⟨hnotBr,
    ⟨S.toSubprogSim ⟨[], [.halt], rfl, rfl⟩ hopC (fun d s hr => by simp [code] at hr),
      S.blockRel_entry hrel⟩,
    ⟨S.toSubprogSimProg ⟨[], [], by simp [p₂], rfl⟩ hopP (fun d s hr => by simp [p₁] at hr)
      (fun cd tgt hb => by simp [p₁] at hb), ⟨rfl, hrel⟩⟩⟩

end Examples

end Cslib.WordRAM.AddressSpace

end
