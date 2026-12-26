/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
import CslibFrontier.Computability.Program.MapComp

/-!
# Register renaming for address-space-based word RAMs

Provides register-view projection (`Cslib.WordRAM.AddressSpace.Data.comap`), frame-preserving
write-back extension (`Cslib.WordRAM.AddressSpace.Data.extend`), syntactic register renaming across
flat and structured syntax (`Op.rename`, `Instr.rename`, `Program.rename`, `Atom.rename`,
`Code.rename`), and zero-overhead semantic transport along injective register maps
`f : Fin r₁ → Fin r₂` (`Op.eval_rename`, `HaltsPeak.rename`, `CodeExecPeak.rename`,
`CodeExecPeak.rename_eq`, `DetReach.rename`), plus `embed_replicate_halt_assemble` for placing a
renamed assembled block inside an enclosing program via zero-shift non-`halt` embedding.

Branch condition renaming reuses `Cslib.WordRAM.Cond.rename`, structured syntax traversal reuses
`Cslib.Program.Code.map`, and register-extension algebra delegates directly to `Function.extend`.
This module is original infrastructure, stays universe-polymorphic in the address space index type
`ι`, and stays independent of `Cslib.DataStructure`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.Data.comap`, `Cslib.WordRAM.AddressSpace.Data.extend`: register-view
  projection and frame-preserving write-back extension on `Data`.
* `Cslib.WordRAM.AddressSpace.Op.rename`, `Cslib.WordRAM.AddressSpace.Instr.rename`,
  `Cslib.WordRAM.AddressSpace.Program.rename`: register renaming on flat syntax.
* `Cslib.WordRAM.AddressSpace.Atom.rename`, `Cslib.WordRAM.AddressSpace.Code.rename`: register
  renaming on primitive atoms and structured `Code`.

## Main results

* `Cslib.WordRAM.AddressSpace.Data.comap_extend`, `Cslib.WordRAM.AddressSpace.Data.extend_extend`,
  `Cslib.WordRAM.AddressSpace.Data.extend_comap`, `Cslib.WordRAM.AddressSpace.Data.extend_set`:
  round-trip, override, and register-update laws for `Data.comap` and `Data.extend`.
* `Cslib.WordRAM.AddressSpace.Data.Bounded.comap`,
  `Cslib.WordRAM.AddressSpace.Data.Bounded.extend`: preservation of CPU word-width boundedness.
* `Cslib.WordRAM.AddressSpace.Op.rename_comp`, `Cslib.WordRAM.AddressSpace.Instr.rename_comp`,
  `Cslib.WordRAM.AddressSpace.Program.rename_comp`, `Cslib.WordRAM.AddressSpace.Atom.rename_comp`,
  `Cslib.WordRAM.AddressSpace.Code.rename_comp`: functoriality of register renaming under function
  composition.
* `Cslib.WordRAM.AddressSpace.Program.readsWidth_rename`,
  `Cslib.WordRAM.AddressSpace.Code.readsWidth_rename`,
  `Cslib.WordRAM.AddressSpace.Code.assemble_rename`,
  `Cslib.WordRAM.AddressSpace.Code.program_rename`: invariance of width-read tracking and
  commutation of renaming with assembly.
* `Cslib.WordRAM.AddressSpace.Op.eval_rename`: data-instruction evaluation commutes with
  `Data.comap` and `Data.extend` along injective register maps.
* `Cslib.WordRAM.AddressSpace.HaltsPeak.rename`: flat halting transport preserving the exact
  postcondition, peak frontiers, and step budget.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.rename`,
  `Cslib.WordRAM.AddressSpace.CodeExecPeak.rename_eq`: structured execution transport along
  injective register embeddings while keeping registers outside `Set.range f` unchanged.
* `Cslib.WordRAM.AddressSpace.DetReach.rename`: bounded-peak deterministic trace transport along an
  injective register map and a zero-shift non-`halt` program embedding.
* `Cslib.WordRAM.AddressSpace.embed_replicate_halt_assemble`: `Contains` and non-`halt` embedding
  witnesses for a `halt`-padded renamed assembled block inside an enclosing program.
-/

public section

namespace Cslib.WordRAM.AddressSpace

variable {ι : Type*} {r₁ r₂ : ℕ}

/-! ## Register projection and write-back extension -/

namespace Data

/-- View `x : Data ι r₂` on `r₁` registers along `f : Fin r₁ → Fin r₂`. -/
@[expose] def comap (f : Fin r₁ → Fin r₂) (x : Data ι r₂) : Data ι r₁ :=
  ⟨x.regs ∘ f, x.addressSpaces⟩

/-- Write the registers and address spaces of `u : Data ι r₁` back into `x : Data ι r₂` along `f`,
preserving every register outside `Set.range f`. -/
@[expose] noncomputable def extend (f : Fin r₁ → Fin r₂) (u : Data ι r₁) (x : Data ι r₂) :
    Data ι r₂ :=
  ⟨Function.extend f u.regs x.regs, u.addressSpaces⟩

/-- Reading register `i` of `x.comap f` reads register `f i` of `x`. -/
@[simp] theorem comap_regs (f : Fin r₁ → Fin r₂) (x : Data ι r₂) (i : Fin r₁) :
    (x.comap f).regs i = x.regs (f i) := rfl

/-- Projecting registers leaves the address space store unchanged. -/
@[simp] theorem comap_addressSpaces (f : Fin r₁ → Fin r₂) (x : Data ι r₂) :
    (x.comap f).addressSpaces = x.addressSpaces := rfl

/-- Extending registers retains the callee address space store `u.addressSpaces`. -/
@[simp] theorem extend_addressSpaces (f : Fin r₁ → Fin r₂) (u : Data ι r₁) (x : Data ι r₂) :
    (u.extend f x).addressSpaces = u.addressSpaces := rfl

/-- Projecting back along an injective register map `f` recovers `u`. -/
theorem comap_extend {f : Fin r₁ → Fin r₂} (hf : f.Injective) (u : Data ι r₁) (x : Data ι r₂) :
    (u.extend f x).comap f = u :=
  Data.ext (funext fun i => hf.extend_apply _ _ i) rfl

/-- A second write-back along `f` overwrites the first. -/
theorem extend_extend (f : Fin r₁ → Fin r₂) (u v : Data ι r₁) (x : Data ι r₂) :
    v.extend f (u.extend f x) = v.extend f x := by
  refine Data.ext (funext fun j => ?_) rfl
  by_cases hj : ∃ i, f i = j <;> simp [extend, Function.extend_def, hj]

/-- Writing a projected register view back into its source data leaves `x` unchanged. -/
theorem extend_comap (f : Fin r₁ → Fin r₂) (x : Data ι r₂) :
    (x.comap f).extend f x = x := by
  refine Data.ext (funext fun j => ?_) rfl
  by_cases hj : ∃ i, f i = j
  · simp only [Data.extend, comap, Function.extend_def, hj, ↓reduceDIte, Function.comp_apply,
      hj.choose_spec]
  · exact Function.extend_apply' _ _ _ hj

/-- Updating register `i` before extending along injective `f` updates register `f i` afterward. -/
theorem extend_set {f : Fin r₁ → Fin r₂} (hf : f.Injective) (u : Data ι r₁) (x : Data ι r₂)
    (i : Fin r₁) (v : ℕ) :
    (u.set i v).extend f x = (u.extend f x).set (f i) v :=
  Data.ext (hf.extend_update _ _ _ _) rfl

/-- Updating an address space bank commutes with `Data.extend`. -/
@[simp] theorem extend_setAddressSpace [DecidableEq ι] (f : Fin r₁ → Fin r₂) (u : Data ι r₁)
    (x : Data ι r₂) (t : ι) (bank : AddressSpace) :
    (u.setAddressSpace t bank).extend f x = (u.extend f x).setAddressSpace t bank := rfl

/-- Reading a mapped register `f i` after extending along injective `f` returns `u.regs i`. -/
theorem extend_regs_apply {f : Fin r₁ → Fin r₂} (hf : f.Injective) (u : Data ι r₁) (x : Data ι r₂)
    (i : Fin r₁) :
    (u.extend f x).regs (f i) = u.regs i :=
  hf.extend_apply _ _ i

/-- Registers outside `Set.range f` keep their original contents from `x`. -/
theorem extend_regs_of_notMem {f : Fin r₁ → Fin r₂} (u : Data ι r₁) (x : Data ι r₂) {j : Fin r₂}
    (hj : j ∉ Set.range f) :
    (u.extend f x).regs j = x.regs j :=
  Function.extend_apply' _ _ _ hj

/-- Projecting registers preserves `Data.Bounded w`. -/
theorem Bounded.comap {w : ℕ} {x : Data ι r₂} (hx : x.Bounded w) (f : Fin r₁ → Fin r₂) :
    (x.comap f).Bounded w :=
  ⟨fun i => hx.1 (f i), hx.2⟩

/-- Frame-preserving extension preserves `Data.Bounded w` whenever every caller register outside
`Set.range f` fits in `w` bits. -/
theorem Bounded.extend {f : Fin r₁ → Fin r₂} {w : ℕ} {u : Data ι r₁} {x : Data ι r₂}
    (hu : u.Bounded w) (hx : ∀ j, j ∉ Set.range f → Fits w (x.regs j)) :
    (u.extend f x).Bounded w := by
  refine ⟨fun j => ?_, hu.2⟩
  by_cases hj : ∃ i, f i = j
  · simp only [Data.extend, Function.extend_def, hj, ↓reduceDIte]
    exact hu.1 hj.choose
  · rw [extend_regs_of_notMem u x hj]
    exact hx j hj

end Data

/-! ## Syntactic register renaming -/

variable {σ : AddressSpaceSig ι} {B : Basis}

/-- Rename every register operand of a flat data instruction along `f : Fin r₁ → Fin r₂`. -/
@[expose] def Op.rename (f : Fin r₁ → Fin r₂) : Op σ B r₁ → Op σ B r₂
  | .const d v => .const (f d) v
  | .copy d s => .copy (f d) (f s)
  | .alu g d args => .alu g (f d) (f ∘ args)
  | .load d t a => .load (f d) t (f a)
  | .store t ht a s => .store t ht (f a) (f s)
  | .grow d t ht => .grow (f d) t ht
  | .shrink t ht => .shrink t ht
  | .addressSpaceLen d t => .addressSpaceLen (f d) t
  | .addressSpaceWidth d t => .addressSpaceWidth (f d) t

/-- Rename every register operand of a flat instruction along `f : Fin r₁ → Fin r₂`. -/
@[expose] def Instr.rename (f : Fin r₁ → Fin r₂) : Instr σ B r₁ → Instr σ B r₂
  | .op o => .op (o.rename f)
  | .jump target => .jump target
  | .branch c target => .branch (c.rename f) target
  | .halt => .halt
  | .rand dst src => .rand (f dst) (f src)

/-- Rename registers across every instruction of a flat program along `f : Fin r₁ → Fin r₂`. -/
@[expose] def Program.rename (f : Fin r₁ → Fin r₂) (p : Program σ B r₁) : Program σ B r₂ :=
  p.map (Instr.rename f)

/-- Rename every register operand of a primitive atom along `f : Fin r₁ → Fin r₂`. -/
@[expose] def Atom.rename (f : Fin r₁ → Fin r₂) : Atom σ B r₁ → Atom σ B r₂
  | .op o => .op (o.rename f)
  | .rand dst src => .rand (f dst) (f src)

/-- Rename registers across a structured program via `Cslib.Program.Code.map`. -/
@[expose] def Code.rename (f : Fin r₁ → Fin r₂) (c : Code σ B r₁) : Code σ B r₂ :=
  c.map (Atom.rename f) (Cond.rename f)

/-- Renaming registers preserves flat program length. -/
@[simp] theorem Program.length_rename (f : Fin r₁ → Fin r₂) (p : Program σ B r₁) :
    (p.rename f).length = p.length :=
  List.length_map _

/-- Renaming registers preserves structured program assembled size. -/
@[simp] theorem Code.size_rename (f : Fin r₁ → Fin r₂) (c : Code σ B r₁) :
    (c.rename f).size = c.size :=
  Cslib.Program.Code.size_map _ _ _

/-- Composing two register renamings on a data instruction renames by `g ∘ f`. -/
theorem Op.rename_comp {r₃ : ℕ} (f : Fin r₁ → Fin r₂) (g : Fin r₂ → Fin r₃) (o : Op σ B r₁) :
    (o.rename f).rename g = o.rename (g ∘ f) := by
  cases o <;> rfl

/-- Composing two register renamings on a flat instruction renames by `g ∘ f`. -/
theorem Instr.rename_comp {r₃ : ℕ} (f : Fin r₁ → Fin r₂) (g : Fin r₂ → Fin r₃)
    (i : Instr σ B r₁) : (i.rename f).rename g = i.rename (g ∘ f) := by
  cases i with
  | op o => exact congrArg Instr.op (o.rename_comp f g)
  | branch cd _ => cases cd <;> rfl
  | jump | halt | rand => rfl

/-- Composing two register renamings on a flat program renames by `g ∘ f`. -/
theorem Program.rename_comp {r₃ : ℕ} (f : Fin r₁ → Fin r₂) (g : Fin r₂ → Fin r₃)
    (p : Program σ B r₁) : (p.rename f).rename g = p.rename (g ∘ f) := by
  simp [Program.rename, Instr.rename_comp]

/-- Composing two register renamings on a primitive atom renames by `g ∘ f`. -/
theorem Atom.rename_comp {r₃ : ℕ} (f : Fin r₁ → Fin r₂) (g : Fin r₂ → Fin r₃)
    (a : Atom σ B r₁) : (a.rename f).rename g = a.rename (g ∘ f) := by
  cases a with
  | op o => exact congrArg Atom.op (o.rename_comp f g)
  | rand => rfl

/-- Composing two register renamings on structured code renames by `g ∘ f`. -/
theorem Code.rename_comp {r₃ : ℕ} (f : Fin r₁ → Fin r₂) (g : Fin r₂ → Fin r₃)
    (c : Code σ B r₁) : (c.rename f).rename g = c.rename (g ∘ f) := by
  rw [Code.rename, Code.rename, Code.rename, Cslib.Program.Code.map_map]
  exact congrFun (congr (congrArg Cslib.Program.Code.map (funext fun a => a.rename_comp f g))
    (funext fun cd => by cases cd <;> rfl)) c

/-- Renaming registers does not affect whether a data instruction reads CPU register width. -/
@[simp] theorem Op.readsWidth_rename (f : Fin r₁ → Fin r₂) (o : Op σ B r₁) :
    (o.rename f).ReadsWidth ↔ o.ReadsWidth := by
  cases o <;> rfl

/-- Renaming registers does not affect whether a flat instruction reads CPU register width. -/
@[simp] theorem Instr.readsWidth_rename (f : Fin r₁ → Fin r₂) (i : Instr σ B r₁) :
    (i.rename f).ReadsWidth ↔ i.ReadsWidth := by
  cases i with
  | op o => exact o.readsWidth_rename f
  | jump | branch | halt | rand => rfl

/-- Renaming registers does not affect whether a flat program reads CPU register width. -/
@[simp] theorem Program.readsWidth_rename (f : Fin r₁ → Fin r₂) (p : Program σ B r₁) :
    (p.rename f).ReadsWidth ↔ p.ReadsWidth := by
  simp [Program.rename, Program.ReadsWidth]

/-- Renaming registers does not affect whether a primitive atom reads CPU register width. -/
@[simp] theorem Atom.readsWidth_rename (f : Fin r₁ → Fin r₂) (a : Atom σ B r₁) :
    (a.rename f).ReadsWidth ↔ a.ReadsWidth := by
  cases a with
  | op o => exact o.readsWidth_rename f
  | rand => rfl

/-- Register renaming on structured code commutes with `Code.assemble`. -/
theorem Code.assemble_rename (f : Fin r₁ → Fin r₂) (c : Code σ B r₁) (pc : ℕ) :
    (c.rename f).assemble pc = (c.assemble pc).rename f := by
  induction c generalizing pc with
  | skip => rfl
  | op a => cases a <;> rfl
  | _ =>
    simp_all [Code.rename, Cslib.Program.Code.map, Code.assemble, Cslib.Program.Code.assemble,
      Program.rename, Instr.rename]

/-- Register renaming on structured code commutes with `Code.program`. -/
theorem Code.program_rename (f : Fin r₁ → Fin r₂) (c : Code σ B r₁) :
    (c.rename f).program = c.program.rename f := by
  simp [Code.program, Code.assemble_rename, Program.rename, Instr.rename]

/-- Renaming registers does not affect whether a structured program reads CPU register width. -/
@[simp] theorem Code.readsWidth_rename (f : Fin r₁ → Fin r₂) (c : Code σ B r₁) :
    (c.rename f).ReadsWidth ↔ c.ReadsWidth := by
  rw [← Code.readsWidth_program, Code.program_rename, Program.readsWidth_rename,
    Code.readsWidth_program]

/-! ## Semantic transport -/

/-- Evaluating a renamed data instruction along an injective register map `f` commutes with
`Data.comap` and `Data.extend`, leaving registers outside `Set.range f` untouched. -/
theorem Op.eval_rename [DecidableEq ι] {f : Fin r₁ → Fin r₂} (hf : f.Injective)
    (o : Op σ B r₁) (w : ℕ) (x : Data ι r₂) :
    (o.rename f).eval w x = (o.eval w (x.comap f)).map fun u => u.extend f x := by
  have hput (d : Fin r₁) (v : ℕ) :
      x.put w (f d) v = ((x.comap f).put w d v).map fun u => u.extend f x := by
    by_cases hv : Fits w v <;>
      simp [Data.put, hv, Data.extend_set hf, Data.extend_comap]
  have hbind (m : Option ℕ) (d : Fin r₁) :
      m.bind (x.put w (f d)) = (m.bind ((x.comap f).put w d)).map fun u => u.extend f x := by
    cases m with
    | none => rfl
    | some v => exact hput d v
  cases o with
  | const d v => exact hput d v
  | copy d s => simp [Op.rename, Op.eval, Data.extend_set hf, Data.extend_comap]
  | alu g d args => exact hbind (B.interp w g ((x.comap f).regs ∘ args)) d
  | load d t a => exact hbind ((x.addressSpaces t).read? (x.regs (f a))) d
  | store _ _ _ _ | shrink _ _ =>
    simp [Op.rename, Op.eval, Option.map_map, Function.comp_def, Data.extend_comap]
  | grow d t _ =>
    by_cases hfit : Fits w ((x.addressSpaces t).frontier + 1) <;>
      simp [Op.rename, Op.eval, hfit, Option.map_map, Function.comp_def, Data.extend_set hf,
        Data.extend_comap]
  | addressSpaceLen d t => exact hput d (x.addressSpaces t).frontier
  | addressSpaceWidth d t => exact hput d (x.addressSpaces t).width

/-- Lift flat halting along any injective register map `f : Fin r₁ → Fin r₂`, preserving the exact
step bound `bound` and postcondition on halting address spaces and peak frontiers. -/
theorem HaltsPeak.rename [DecidableEq ι] {f : Fin r₁ → Fin r₂} (hf : f.Injective)
    {w bound pc : ℕ} {p : Program σ B r₁} {x : Data ι r₂}
    {post : AddressSpaceStore ι → (ι → ℕ) → Prop}
    (h : HaltsPeak w p ⟨pc, x.comap f⟩ post bound) :
    HaltsPeak w (p.rename f) ⟨pc, x⟩ post bound := by
  generalize hs : (⟨pc, x.comap f⟩ : State ι r₁) = s at h
  induction h generalizing pc x with
  | halt hpc hp =>
    cases hs
    exact .halt (by simp [Program.rename, hpc, Instr.rename]) hp
  | @op _ o u _ _ hpc heval _ ih =>
    cases hs
    refine .op (o := o.rename f) (by simp [Program.rename, hpc, Instr.rename]) ?_
      (ih (congrArg (State.mk _) (Data.comap_extend hf u x)))
    rw [Op.eval_rename hf, heval]
    rfl
  | jump hpc _ ih =>
    cases hs
    exact .jump (by simp [Program.rename, hpc, Instr.rename]) (ih rfl)
  | @branch _ c target _ _ hpc _ ih =>
    cases hs
    have hcond : (c.rename f).Holds ⟨x.regs, fun _ => 0⟩ ↔
        c.Holds ⟨(x.comap f).regs, fun _ => 0⟩ :=
      Cond.holds_rename c ⟨x.regs, fun _ => 0⟩
    refine HaltsPeak.branch (c := c.rename f) (target := target)
      (by simp [Program.rename, hpc, Instr.rename]) (ih ?_)
    simp only [hcond]

/-- Lift structured execution along any injective register embedding `f : Fin r₁ → Fin r₂`,
preserving peak frontiers, the step budget `bound`, and every register outside `Set.range f`. -/
theorem CodeExecPeak.rename [DecidableEq ι] {f : Fin r₁ → Fin r₂} (hf : f.Injective)
    {w bound : ℕ} {c : Code σ B r₁} {x : Data ι r₂}
    {post : Data ι r₁ → (ι → ℕ) → Prop}
    (h : CodeExecPeak w c (x.comap f) post bound) :
    CodeExecPeak w (c.rename f) x (fun z peak => ∃ u, post u peak ∧ z = u.extend f x) bound := by
  have hmap := h.map (Atom.rename f) (Cond.rename f) (fun u => u.extend f x) id
    (fun _ => rfl) (fun _ _ => rfl)
    (fun o a b he => ⟨o.rename f, rfl, by
      rw [Op.eval_rename hf, Data.comap_extend hf, he, Option.map_some, Data.extend_extend]⟩)
    (fun cd a => (Cond.holds_rename cd _).trans
      (Iff.of_eq (congrArg (fun d : Data ι r₁ => cd.Holds ⟨d.regs, fun _ => 0⟩)
        (Data.comap_extend hf a x))))
  rw [Data.extend_comap] at hmap
  exact hmap.mono (fun _ _ ⟨u, _, hp, hz, rfl⟩ => ⟨u, hp, hz⟩) le_rfl

/-- Deterministic post-state specialization of `CodeExecPeak.rename`. -/
theorem CodeExecPeak.rename_eq [DecidableEq ι] {f : Fin r₁ → Fin r₂} (hf : f.Injective)
    {w bound : ℕ} {c : Code σ B r₁} {x : Data ι r₂} {y : Data ι r₁}
    {peakPost : (ι → ℕ) → Prop}
    (h : CodeExecPeak w c (x.comap f) (fun u peak => u = y ∧ peakPost peak) bound) :
    CodeExecPeak w (c.rename f) x (fun z peak => z = y.extend f x ∧ peakPost peak) bound :=
  (h.rename hf).mono (fun _ _ ⟨_, ⟨rfl, hp⟩, hz⟩ => ⟨hz, hp⟩) le_rfl

section NonHaltEmbed

variable {r₃ : ℕ} {f : Fin r₂ → Fin r₃} {p₂ : Program σ B r₂} {p₃ : Program σ B r₃}

/-- Lift a `DetReach` trace along an injective register map `f` and a zero-shift embedding agreeing
on all non-`halt` instructions, preserving registers outside `Set.range f` via `Data.extend`. -/
theorem DetReach.rename [DecidableEq ι] (hf : f.Injective)
    (hp : ∀ (pc : ℕ) (i : Instr σ B r₂),
      p₂[pc]? = some i → i ≠ .halt → p₃[pc]? = some (i.rename f))
    {w pc k : ℕ} {pk : ι → ℕ} {x : Data ι r₃} {s' : State ι r₂}
    (h : DetReach w p₂ pk ⟨pc, x.comap f⟩ s' k) :
    DetReach w p₃ pk ⟨pc, x⟩ ⟨s'.pc, s'.data.extend f x⟩ k := by
  have hstep : ∀ {s t : State ι r₂}, AddressSpace.step w p₂ s = .next t →
      AddressSpace.step w p₃ ⟨s.pc, s.data.extend f x⟩ = .next ⟨t.pc, t.data.extend f x⟩ := by
    intro s t hs
    rcases hpc : p₂[s.pc]? with _ | (o | tgt | ⟨cd, tgt⟩ | _ | _) <;>
      simp only [AddressSpace.step, hpc] at hs
    all_goals try contradiction
    · cases hev : o.eval w s.data with
      | none => simp [hev] at hs
      | some y =>
        simp only [hev, Outcome.next.injEq] at hs
        subst hs
        simp only [AddressSpace.step, hp s.pc _ hpc (by simp), Instr.rename, Op.eval_rename hf,
          Data.comap_extend hf, hev, Option.map_some, Data.extend_extend]
    · cases hs
      simp [AddressSpace.step, hp s.pc _ hpc (by simp), Instr.rename]
    · cases hs
      have hcd : (cd.rename f).Holds ⟨(s.data.extend f x).regs, fun _ => 0⟩ ↔
          cd.Holds ⟨s.data.regs, fun _ => 0⟩ :=
        (Cond.holds_rename cd _).trans (iff_of_eq (congrArg
          (fun d : Data ι r₂ => cd.Holds ⟨d.regs, fun _ => 0⟩) (Data.comap_extend hf s.data x)))
      simp [AddressSpace.step, hp s.pc _ hpc (by simp), Instr.rename, hcd]
  have hgo : ∀ {a b : State ι r₂} {n : ℕ}, DetReach w p₂ pk a b n →
      DetReach w p₃ pk ⟨a.pc, a.data.extend f x⟩ ⟨b.pc, b.data.extend f x⟩ n := by
    intro a b n hd
    induction hd with
    | refl hfr => exact .refl hfr
    | step hfr hs _ ih => exact .step hfr (hstep hs) ih
  simpa only [Data.extend_comap] using hgo h

/-- If `p₃` contains `(c.rename f).assemble pc` at `pc`, then the `halt`-padded program
`List.replicate pc .halt ++ c.assemble pc` contains `c.assemble pc` at `pc` and embeds all of its
non-`halt` instructions into `p₃` along `Instr.rename f`. -/
theorem embed_replicate_halt_assemble {c : Code σ B r₂} {pc : ℕ}
    (hp : Cslib.Program.Contains p₃ pc ((c.rename f).assemble pc)) :
    Cslib.Program.Contains (List.replicate pc .halt ++ c.assemble pc) pc (c.assemble pc) ∧
      ∀ (k : ℕ) (i : Instr σ B r₂), (List.replicate pc .halt ++ c.assemble pc)[k]? = some i →
        i ≠ .halt → p₃[k]? = some (i.rename f) := by
  refine ⟨⟨List.replicate pc .halt, [], by simp, List.length_replicate⟩, fun k i hk hne => ?_⟩
  by_cases hlt : k < pc
  · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate, ite_eq_left hlt] at hk
    exact (hne (Option.some.inj hk).symm).elim
  · have hge : pc ≤ k := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right (by simp [hge]), List.length_replicate] at hk
    obtain ⟨pre, post, rfl, hlen⟩ := hp
    rw [Code.assemble_rename, Program.rename, List.append_assoc,
      List.getElem?_append_right (by omega), hlen,
      List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.mp hk).1),
      List.getElem?_map, hk]
    rfl

end NonHaltEmbed

end Cslib.WordRAM.AddressSpace

end
