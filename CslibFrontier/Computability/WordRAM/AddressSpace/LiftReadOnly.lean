/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Lift
public import CslibFrontier.Computability.WordRAM.StoreFree

/-!
# Read-only and port-free lifting of bounded word-RAM programs

This module lifts single-memory structured `Cslib.WordRAM.Code` into address-space `CodeExecPeak`
without `canWrite`:

* `Code.ofCodeReadOnly t c` forwards loads to an arbitrary port `t : ι` and maps unreachable
  `store a s` leaves to `copy a a`. When `c.StoreFree`, `ExecBounded` lifts with identical step
  budget, unchanged address spaces, and exact initial frontier peaks, needing no register-fit or
  port-width lower-bound hypothesis.
* `Code.ofCodeRegOnly c` additionally maps `load d a` to `copy d d` and mentions no port of `ι` at
  all. Any `ExecBounded` at bound `L = 0` lifts onto it directly with no syntactic premise, since
  `BoundedAccess 0` rules out both loads and stores at runtime.

## Main definitions

* `Cslib.WordRAM.AddressSpace.liftReadOnlyOp`, `Cslib.WordRAM.AddressSpace.Code.ofCodeReadOnly`:
  read-only embedding of `WordRAM.Op` and `WordRAM.Code` onto an arbitrary port `t`.
* `Cslib.WordRAM.AddressSpace.liftRegOnlyOp`, `Cslib.WordRAM.AddressSpace.Code.ofCodeRegOnly`:
  port-free embedding mapping loads and stores to self-copies.

## Main results

* `Cslib.WordRAM.AddressSpace.Code.readsWidth_ofCodeReadOnly`,
  `Cslib.WordRAM.AddressSpace.Code.readsWidth_ofCodeRegOnly`: both lifts preserve CPU word-width
  reads exactly.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.of_execBounded_storeFree`: deterministic bounded lifting
  of store-free executions into `CodeExecPeak` on `Code.ofCodeReadOnly t c`.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.of_execBounded_zero`: port-free deterministic lifting of
  `L = 0` bounded executions into `CodeExecPeak` on `Code.ofCodeRegOnly c`.
-/

public section

namespace Cslib.WordRAM.AddressSpace

variable {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}

/-- Lift a `WordRAM.Op` onto an arbitrary port `t` of `σ`, mapping `store a s` to `copy a a` so no
`canWrite` witness is needed. -/
@[expose] def liftReadOnlyOp {ι : Type*} {σ : AddressSpaceSig ι} (t : ι) :
    WordRAM.Op B r → Op σ B r
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu f d args => .alu f d args
  | .load d a => .load d t a
  | .store a _ => .copy a a

/-- Lift structured `WordRAM.Code` onto an arbitrary port `t` via `liftReadOnlyOp`, forwarding
`rand` to `Atom.rand` and preserving control flow. -/
@[expose] def Code.ofCodeReadOnly {ι : Type*} {σ : AddressSpaceSig ι} (t : ι)
    (c : WordRAM.Code B r) : Code σ B r :=
  c.map (fun
    | .inl o => .op (liftReadOnlyOp t o)
    | .inr (dst, src) => .rand dst src) id

/-- Lift a `WordRAM.Op` without referencing any port, mapping both `load d a` and `store a s` to
self-copies (intended for `L = 0` / register-only executions where neither runs). -/
@[expose] def liftRegOnlyOp {ι : Type*} {σ : AddressSpaceSig ι} :
    WordRAM.Op B r → Op σ B r
  | .const d v => .const d v
  | .copy d s => .copy d s
  | .alu f d args => .alu f d args
  | .load d _ => .copy d d
  | .store a _ => .copy a a

/-- Port-free lift of structured `WordRAM.Code` via `liftRegOnlyOp`, forwarding `rand` to
`Atom.rand` and preserving control flow. -/
@[expose] def Code.ofCodeRegOnly {ι : Type*} {σ : AddressSpaceSig ι}
    (c : WordRAM.Code B r) : Code σ B r :=
  c.map (fun
    | .inl o => .op (liftRegOnlyOp o)
    | .inr (dst, src) => .rand dst src) id

/-- Port-free lifting of structured code preserves its assembled instruction count. -/
@[simp] theorem Code.size_ofCodeRegOnly {ι : Type*} {σ : AddressSpaceSig ι}
    (c : WordRAM.Code B r) : (Code.ofCodeRegOnly (σ := σ) c).size = c.size :=
  Cslib.Program.Code.size_map _ _ _

private theorem readsWidth_map_op (f : WordRAM.Op B r → Op σ B r)
    (hf : ∀ o, (f o).ReadsWidth ↔ o.ReadsWidth) (c : WordRAM.Code B r) :
    Code.ReadsWidth
        (c.map (fun | .inl o => Atom.op (f o) | .inr (dst, src) => Atom.rand dst src) id) ↔
      c.ReadsWidth := by
  induction c with
  | op o =>
    simp [Cslib.Program.Code.map, Code.ReadsWidth, Atom.ReadsWidth, WordRAM.Code.ReadsWidth, hf o]
  | _ =>
    simp_all [Cslib.Program.Code.map, Code.ReadsWidth, Atom.ReadsWidth, WordRAM.Code.ReadsWidth,
      or_and_right, exists_or]

/-- Read-only lifted code reads the CPU word width iff the source `WordRAM.Code` does. -/
@[simp] theorem Code.readsWidth_ofCodeReadOnly (t : ι) (c : WordRAM.Code B r) :
    (Code.ofCodeReadOnly (σ := σ) t c).ReadsWidth ↔ c.ReadsWidth :=
  readsWidth_map_op (liftReadOnlyOp t)
    (fun o => by cases o <;> simp [liftReadOnlyOp, Op.ReadsWidth, WordRAM.Op.ReadsWidth]) c

/-- Port-free lifted code reads the CPU word width iff the source `WordRAM.Code` does. -/
@[simp] theorem Code.readsWidth_ofCodeRegOnly (c : WordRAM.Code B r) :
    (Code.ofCodeRegOnly (σ := σ) c).ReadsWidth ↔ c.ReadsWidth :=
  readsWidth_map_op liftRegOnlyOp
    (fun o => by cases o <;> simp [liftRegOnlyOp, Op.ReadsWidth, WordRAM.Op.ReadsWidth]) c

private theorem not_mem_ops_map_grow {α : Type*} (f : α → Atom σ B r)
    (hf : ∀ x d t ht, f x ≠ .op (.grow d t ht)) (c : Cslib.Program.Code α (Cond r)) :
    ∀ d t ht, Atom.op (.grow d t ht) ∉ (c.map f id).ops := by
  induction c with
  | skip => simp [Cslib.Program.Code.map]
  | op a =>
    intro d t ht hmem
    simp only [Cslib.Program.Code.map, Cslib.Program.Code.ops, List.mem_singleton] at hmem
    exact hf a d t ht hmem.symm
  | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ =>
    intro d t ht hmem
    simp only [Cslib.Program.Code.map, Cslib.Program.Code.ops, List.mem_append] at hmem
    exact hmem.elim (ih₁ d t ht) (ih₂ d t ht)
  | loop _ _ ih | loopUntil _ _ ih => exact ih

private theorem exec_ofCodeReadOnly [DecidableEq ι] {w L n : ℕ} {t : ι} {c : WordRAM.Code B r}
    {s : AddressSpaceStore ι} {u y : WordRAM.Data r}
    (hL : L ≤ (s t).frontier) (hmem : ∀ a < L, Fits w ((s t).mem a))
    (hc : c.StoreFree) (hu : u.mem = (s t).mem)
    (h : ExecBoundedExact w L c u y n) :
    y.mem = (s t).mem ∧
      Cslib.Program.Exec (instructionSet w σ B r) (Code.ofCodeReadOnly t c)
        ⟨u.regs, s⟩ ⟨y.regs, s⟩ n := by
  induction h with
  | skip => exact ⟨hu, .skip⟩
  | @op o a b hb he =>
    cases o with
    | const d v =>
      obtain ⟨hv, rfl⟩ := WordRAM.Data.put_eq_some.mp he
      exact ⟨hu, Cslib.Program.Exec.op (Data.put_eq_some.mpr ⟨hv, rfl⟩)⟩
    | copy d src =>
      cases he
      exact ⟨hu, Cslib.Program.Exec.op rfl⟩
    | alu f d args =>
      obtain ⟨v, hinterp, hv, rfl⟩ := WordRAM.Op.eval_alu_eq_some.mp he
      exact ⟨hu, Cslib.Program.Exec.op
        (Option.bind_eq_some_iff.mpr ⟨v, hinterp, Data.put_eq_some.mpr ⟨hv, rfl⟩⟩)⟩
    | load d addr =>
      cases he
      have ha : a.regs addr < (s t).frontier := lt_of_lt_of_le hb hL
      refine ⟨hu, Cslib.Program.Exec.op (Option.bind_eq_some_iff.mpr ⟨(s t).mem (a.regs addr),
        by simp [AddressSpace.read?, ha],
        Data.put_eq_some.mpr ⟨hmem _ hb, by simp [Data.set, hu]⟩⟩)⟩
    | store _ _ => exact hc.elim
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨hm₁, he₁⟩ := ih₁ hc.1 hu
    obtain ⟨hm₂, he₂⟩ := ih₂ hc.2 hm₁
    exact ⟨hm₂, he₁.seq he₂⟩
  | branch_pos hcd _ ih =>
    obtain ⟨hm, he⟩ := ih hc.1 hu
    exact ⟨hm, .branch_pos ((cond_holds_congr_mem _ _ _).mpr hcd) he⟩
  | branch_neg hcd _ ih =>
    obtain ⟨hm, he⟩ := ih hc.2 hu
    exact ⟨hm, .branch_neg (mt (cond_holds_congr_mem _ _ _).mp hcd) he⟩
  | loop_exit hcd => exact ⟨hu, .loop_exit (mt (cond_holds_congr_mem _ _ _).mp hcd)⟩
  | loop_iter hcd _ _ ihb ihl =>
    obtain ⟨hm₁, he₁⟩ := ihb hc hu
    obtain ⟨hm₂, he₂⟩ := ihl hc hm₁
    exact ⟨hm₂, .loop_iter ((cond_holds_congr_mem _ _ _).mpr hcd) he₁ he₂⟩
  | loopUntil_exit hcd => exact ⟨hu, .loopUntil_exit ((cond_holds_congr_mem _ _ _).mpr hcd)⟩
  | loopUntil_iter hcd _ _ ihb ihl =>
    obtain ⟨hm₁, he₁⟩ := ihb hc hu
    obtain ⟨hm₂, he₂⟩ := ihl hc hm₁
    exact ⟨hm₂, .loopUntil_iter (mt (cond_holds_congr_mem _ _ _).mp hcd) he₁ he₂⟩

/-- Lift an `L`-bounded execution of store-free code `c` on `x.toWordRAMData t` into `CodeExecPeak`
on `Code.ofCodeReadOnly t c`, leaving every address space unchanged and recording initial frontiers
as exact peaks. No `canWrite`, register-fit, or `w ≤ width` bound is required since no store runs.
-/
theorem CodeExecPeak.of_execBounded_storeFree [DecidableEq ι] {w L T : ℕ} {t : ι}
    {c : WordRAM.Code B r} {x : Data ι r} {y : WordRAM.Data r}
    (hc : c.StoreFree) (hL : L ≤ (x.addressSpaces t).frontier)
    (hmem : ∀ a < L, Fits w ((x.addressSpaces t).mem a))
    (h : ExecBounded w L c (x.toWordRAMData t) y T) :
    CodeExecPeak (σ := σ) w (Code.ofCodeReadOnly t c) x
      (fun z peak => z = ⟨y.regs, x.addressSpaces⟩ ∧
        ∀ i, peak i = (x.addressSpaces i).frontier) T :=
  let ⟨_, hn, hex⟩ := h
  (of_program_exec
    (not_mem_ops_map_grow _ (fun a _ _ _ => by rcases a with (_ | _ | _ | _ | _) | _ <;> simp
      [liftReadOnlyOp]) c)
    (exec_ofCodeReadOnly (σ := σ) hL hmem hc rfl hex).2).mono
    (fun _ _ ⟨hz, hp⟩ => ⟨hz, congrFun hp⟩) hn

/-- Lift any `ExecBounded` execution at bound `L = 0` into `CodeExecPeak` on port-free
`Code.ofCodeRegOnly c` with unchanged address spaces and exact initial frontier peaks; no syntactic
premise or port witness in `ι` is required because `BoundedAccess 0` forbids loads and stores at
runtime. -/
theorem CodeExecPeak.of_execBounded_zero [DecidableEq ι] {w T : ℕ} {mem : ℕ → ℕ}
    {c : WordRAM.Code B r} {x : Data ι r} {y : WordRAM.Data r}
    (h : ExecBounded w 0 c ⟨x.regs, mem⟩ y T) :
    CodeExecPeak (σ := σ) w (Code.ofCodeRegOnly c) x
      (fun z peak => z = ⟨y.regs, x.addressSpaces⟩ ∧
        ∀ i, peak i = (x.addressSpaces i).frontier) T := by
  obtain ⟨n, hn, hex⟩ := h
  have hex' : Cslib.Program.Exec (instructionSet w σ B r) (Code.ofCodeRegOnly c)
      ⟨x.regs, x.addressSpaces⟩ ⟨y.regs, x.addressSpaces⟩ n := by
    refine Cslib.Program.Exec.map (I := boundedInstructionSet w 0 B r)
      (J := instructionSet w σ B r) (state := fun u : WordRAM.Data r => ⟨u.regs, x.addressSpaces⟩)
      ?_ (fun cd u => cond_holds_congr_mem cd u.regs u.mem) hex
    rintro (o | _) u v huv
    · obtain ⟨hb, he⟩ := boundedInstructionSet_eval_eq_some.mp huv
      cases o with
      | const d val =>
        obtain ⟨hfit, rfl⟩ := WordRAM.Data.put_eq_some.mp he
        exact Data.put_eq_some.mpr ⟨hfit, rfl⟩
      | copy d s =>
        cases he
        rfl
      | alu f d args =>
        obtain ⟨val, hinterp, hfit, rfl⟩ := WordRAM.Op.eval_alu_eq_some.mp he
        exact Option.bind_eq_some_iff.mpr ⟨val, hinterp, Data.put_eq_some.mpr ⟨hfit, rfl⟩⟩
      | load | store => exact absurd hb (Nat.not_lt_zero _)
    · cases huv
  exact (of_program_exec
    (not_mem_ops_map_grow _ (fun a _ _ _ => by rcases a with (_ | _ | _ | _ | _) | _ <;> simp
      [liftRegOnlyOp]) c)
    hex').mono (fun _ _ ⟨hz, hp⟩ => ⟨hz, congrFun hp⟩) hn

/-- Register renaming commutes with `Code.ofCodeRegOnly`. -/
theorem Code.rename_ofCodeRegOnly {ι : Type*} {σ : AddressSpaceSig ι} {r' : ℕ}
    (f : Fin r → Fin r') (c : WordRAM.Code B r) :
    (Code.ofCodeRegOnly (σ := σ) c).rename f = Code.ofCodeRegOnly (c.rename f) := by
  induction c with
  | op o => cases o <;> rfl
  | _ => simp_all [Code.ofCodeRegOnly, Code.rename, WordRAM.Code.rename, GenericOp.rename,
      Cslib.Program.Code.map, Atom.rename]

/-! ## Boundary witness -/

section Examples

private def exROSig : AddressSpaceSig Unit := fun () => .readOnly

private def exROInit : Data Unit 2 :=
  Data.init fun () => AddressSpace.ofList 2 [3]

-- Boundary: loads from a `.readOnly` port whose cell width `2` is strictly below `w = 8`.
private example : CodeExecPeak (σ := exROSig) (B := .exact) 8
    (Code.ofCodeReadOnly () (.op (.load 1 0))) exROInit
    (fun z pk => z.regs 1 = 3 ∧ z.addressSpaces = exROInit.addressSpaces ∧ pk () = 1) 1 := by
  have hb : ExecBounded (B := .exact) 8 1 (.op (.load 1 0)) (exROInit.toWordRAMData ())
      ((exROInit.toWordRAMData ()).set 1 3) 1 :=
    ExecBounded.load (by decide)
  exact (CodeExecPeak.of_execBounded_storeFree (σ := exROSig) (L := 1) (c := .op (.load 1 0))
    trivial le_rfl
    (fun a ha => by
      have : a = 0 := by omega
      subst this
      decide) hb).mono (fun _ _ ⟨hz, hpk⟩ => hz ▸ ⟨rfl, rfl, hpk ()⟩) le_rfl

end Examples

end Cslib.WordRAM.AddressSpace

end
