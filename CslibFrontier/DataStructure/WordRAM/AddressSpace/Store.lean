/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace
public import CslibFrontier.DataStructure.StateTransition
import CslibFrontier.DataStructure.StateTransition.OfFn

/-!
# Multi-port address-space store as a state-transition specification

`Store.spec σ w` is a capability-indexed multi-port memory oracle over
`Cslib.WordRAM.AddressSpaceStore ι`, mirroring the six store-touching instructions of
`Cslib.WordRAM.AddressSpace.Op` (`load`, `store`, `grow`, `shrink`, `addressSpaceLen`, and
`addressSpaceWidth`) with unit operation charge. Mutating constructors carry the corresponding
boolean capability witness from `σ : AddressSpaceSig ι` (`canWrite`, `canGrow`, `canShrink`), so
programs over `Store.Prog σ` cannot alter any port whose mode forbids writing (`clientState_ro`).

The transition function `step` is total and independent of the CPU register width `w`: its three
mutating branches delegate directly to `AddressSpace.write?`, `AddressSpace.push?`, and
`AddressSpace.pop?` with an explicit `Option.getD` fallback leaving port `t` unchanged when the
partial operation returns `none` (`push? 0` always succeeds since `0` fits every cell width).
Separately, `valid w` records the exact admissibility preconditions needed at CPU width `w`
(including `Fits w ((s t).mem a)` on `read`, `Fits (s t).width v` on `write` since a port's cell
width may differ from `w`, `Fits w ((s t).frontier + 1)` on `grow`, and `1 ≤ (s t).frontier` on
`shrink`, so the fallback is never exercised on admissible runs). At `w = 0`, `grow` is always
inadmissible while `shrink` remains admissible whenever `1 ≤ (s t).frontier`. Programs are
parameterized by a universe-polymorphic port index type `ι : Type u` and keep result types in `Type`
to match `Op.Result` and `PFunctor.FreeM.liftM`. The `Op.len` constructor is included in `Op`
without a standalone `Store.len` client abbreviation or `Realizes.len` rule, which are omitted here
until their first caller. All definitions and results are original library infrastructure.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.Store.Op`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.Op.Result`: the six capability-guarded store
  operations and their observation types (`ℕ` or `Unit`).
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.step`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.valid`: width-free total transition function and
  CPU-width-indexed admissibility predicate.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.spec`: deterministic `StateTransitionSpec` for
  signature `σ` at CPU register width `w`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.Prog`: adaptive `PFunctor.FreeM` client programs
  over `Op σ`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.read`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.write`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.grow`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.shrink`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.width`: single-operation client programs for
  reading, writing, growing, shrinking, and querying a port's stored cell width.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.cost`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.peak`: unit-charge operation count and pointwise
  peak frontier along the width-free run of a client program.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.weaken`: transport of a client program along a
  pointwise inclusion of port capabilities `σ₁ ≤ σ₂` via `PFunctor.FreeM.liftM`.

## Main results

* `Cslib.DataStructure.WordRAM.AddressSpace.Store.clientResult_width`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.clientState_width`: the returned value and final
  store of `spec σ w` do not depend on `w`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.validHistory_bind`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.cost_bind`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.peak_bind`: sequential composition laws for
  history admissibility, unit-charge cost, and pointwise peak frontier across `PFunctor.FreeM.bind`.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.clientState_ro`: a program never modifies any
  port `t` with `(σ t).canWrite = false`, even without history admissibility.
* `Cslib.DataStructure.WordRAM.AddressSpace.Store.clientResult_weaken`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.clientState_weaken`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.validHistory_weaken`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.cost_weaken`,
  `Cslib.DataStructure.WordRAM.AddressSpace.Store.peak_weaken`: capability weakening preserves
  result, final store, history admissibility, cost, and pointwise peak frontier.
-/

public section

namespace Cslib.DataStructure.WordRAM.AddressSpace.Store

open Cslib.WordRAM (AddressSpaceMode AddressSpaceSig AddressSpaceStore Fits)

universe u

/-! ## Operations, transition, and specification -/

/-- Capability-guarded operations on a multi-port address-space store with signature `σ`. -/
inductive Op {ι : Type u} (σ : AddressSpaceSig ι) : Type u
  /-- Read cell `addr` of port `t`. -/
  | read (t : ι) (addr : ℕ)
  /-- Write `val` into cell `addr` of writable port `t`. -/
  | write (t : ι) (ht : (σ t).canWrite = true) (addr val : ℕ)
  /-- Append one zero-initialized cell to growable port `t` and return its previous frontier. -/
  | grow (t : ι) (ht : (σ t).canGrow = true)
  /-- Pop the last cell of shrinkable port `t`, clearing the released slot to `0`. -/
  | shrink (t : ι) (ht : (σ t).canShrink = true)
  /-- Return the current frontier of port `t`. -/
  | len (t : ι)
  /-- Return the stored cell bit-width of port `t`. -/
  | width (t : ι)

variable {ι : Type u}

/-- Observation type of each store operation: `Unit` for `write` and `shrink`, `ℕ` otherwise. -/
abbrev Op.Result {σ : AddressSpaceSig ι} : Op σ → Type
  | .read _ _ | .grow _ _ | .len _ | .width _ => ℕ
  | .write _ _ _ _ | .shrink _ _ => Unit

/-- Total, CPU-width-free transition function for a single store operation. Mutating operations
delegate directly to `AddressSpace.write?`, `AddressSpace.push?`, and `AddressSpace.pop?`, leaving
port `t` unchanged via `Option.getD` when the partial operation returns `none`; out-of-bounds,
non-fitting, and empty-port steps (along with CPU-width bounds) are excluded by `valid`. -/
@[expose] def step [DecidableEq ι] {σ : AddressSpaceSig ι} (s : AddressSpaceStore ι) :
    (o : Op σ) → AddressSpaceStore ι × o.Result
  | .read t a => (s, (s t).mem a)
  | .write t _ a v => (Function.update s t (((s t).write? a v).getD (s t)), ())
  | .grow t _ => (Function.update s t (((s t).push? 0).getD (s t)), (s t).frontier)
  | .shrink t _ => (Function.update s t ((s t).pop?.getD (s t)), ())
  | .len t => (s, (s t).frontier)
  | .width t => (s, (s t).width)

/-- Admissibility of a single store operation at CPU register width `w`, matching the exact
non-faulting preconditions of `AddressSpace.Op.eval w`. -/
@[expose] def valid {σ : AddressSpaceSig ι} (w : ℕ) (s : AddressSpaceStore ι) : Op σ → Prop
  | .read t a => a < (s t).frontier ∧ Fits w ((s t).mem a)
  | .write t _ a v => a < (s t).frontier ∧ Fits (s t).width v
  | .grow t _ => Fits w ((s t).frontier + 1)
  | .shrink t _ => 1 ≤ (s t).frontier
  | .len t => Fits w (s t).frontier
  | .width t => Fits w (s t).width

/-- Deterministic multi-port address-space oracle for signature `σ` at CPU register width `w`. -/
abbrev spec [DecidableEq ι] (σ : AddressSpaceSig ι) (w : ℕ) : StateTransitionSpec.{u, u, 0} :=
  StateTransitionSpec.ofFn (State := AddressSpaceStore ι) (Op := Op σ) (Result := Op.Result)
    step (valid w)

/-! ## Client programs, cost, peak, and capability weakening -/

/-- Adaptive client programs over the store oracle for signature `σ`. -/
abbrev Prog (σ : AddressSpaceSig ι) (α : Type) : Type u :=
  PFunctor.FreeM ⟨Op σ, Op.Result⟩ α

/-- Read cell `a` of port `t`. -/
abbrev read {σ : AddressSpaceSig ι} (t : ι) (a : ℕ) : Prog σ ℕ :=
  PFunctor.FreeM.lift (P := ⟨Op σ, Op.Result⟩) (.read t a)

/-- Write `v` into cell `a` of writable port `t`. -/
abbrev write {σ : AddressSpaceSig ι} (t : ι) (ht : (σ t).canWrite = true) (a v : ℕ) :
    Prog σ Unit :=
  PFunctor.FreeM.lift (P := ⟨Op σ, Op.Result⟩) (.write t ht a v)

/-- Append one zero-initialized cell to growable port `t` and return its previous frontier. -/
abbrev grow {σ : AddressSpaceSig ι} (t : ι) (ht : (σ t).canGrow = true) : Prog σ ℕ :=
  PFunctor.FreeM.lift (P := ⟨Op σ, Op.Result⟩) (.grow t ht)

/-- Pop the last cell of shrinkable port `t`, clearing the released slot to `0`. -/
abbrev shrink {σ : AddressSpaceSig ι} (t : ι) (ht : (σ t).canShrink = true) : Prog σ Unit :=
  PFunctor.FreeM.lift (P := ⟨Op σ, Op.Result⟩) (.shrink t ht)

/-- Read the stored cell bit-width of port `t`. -/
abbrev width {σ : AddressSpaceSig ι} (t : ι) : Prog σ ℕ :=
  PFunctor.FreeM.lift (P := ⟨Op σ, Op.Result⟩) (.width t)

/-- Unit-charge operation count of `p` from initial store `s`, evaluated via `spec σ 0`. -/
@[expose] def cost [DecidableEq ι] {σ : AddressSpaceSig ι} {α : Type}
    (p : Prog σ α) (s : AddressSpaceStore ι) : ℕ :=
  (spec σ 0).totalCost (fun _ _ => 1) s ((spec σ 0).clientHistory s p)

/-- Peak frontier of port `t` reached while running `p` from `s`, including the initial,
intermediate, and final stores along the width-free run. -/
@[expose] def peak [DecidableEq ι] {σ : AddressSpaceSig ι} {α : Type}
    (p : Prog σ α) (s : AddressSpaceStore ι) (t : ι) : ℕ :=
  match p with
  | .pure _ => (s t).frontier
  | .liftBind o k => max (s t).frontier (peak (k (step s o).2) (step s o).1 t)

/-- Coerce a store program along a pointwise inclusion of port capabilities `σ₁ ≤ σ₂`. -/
@[expose] def weaken {σ₁ σ₂ : AddressSpaceSig ι} {α : Type}
    (hσ : σ₁ ≤ σ₂) (p : Prog σ₁ α) : Prog σ₂ α :=
  PFunctor.FreeM.liftM (P := ⟨Op σ₁, Op.Result⟩) (m := Prog σ₂) (fun (o : Op σ₁) =>
    match o with
    | .read t a => read t a
    | .write t ht a v => write t (And.left (hσ t) ht) a v
    | .grow t ht => grow t (And.left (And.right (hσ t)) ht)
    | .shrink t ht => shrink t (And.right (And.right (hσ t)) ht)
    | .len t => PFunctor.FreeM.lift (P := ⟨Op σ₂, Op.Result⟩) (.len t)
    | .width t => width t) p

/-! ## Width independence, sequencing, read-only framing, and weakening laws -/

section Laws

variable [DecidableEq ι] {σ σ₁ σ₂ : AddressSpaceSig ι} {α β : Type}

/-- The result returned by running `p` under `spec σ w` does not depend on `w`. -/
theorem clientResult_width (w : ℕ) (p : Prog σ α) (s : AddressSpaceStore ι) :
    (spec σ w).clientResult s p = (spec σ 0).clientResult s p :=
  congrArg Prod.fst
    (StateTransitionSpec.runClient_ofFn_valid (step (σ := σ)) (valid w) (valid 0) s p)

/-- The final store reached by running `p` under `spec σ w` does not depend on `w`. -/
theorem clientState_width (w : ℕ) (p : Prog σ α) (s : AddressSpaceStore ι) :
    (spec σ w).clientState s p = (spec σ 0).clientState s p :=
  congrArg (fun ((_, s', _) : α × AddressSpaceStore ι × List (Op σ)) => s')
    (StateTransitionSpec.runClient_ofFn_valid (step (σ := σ)) (valid w) (valid 0) s p)

/-- Admissibility of a sequential client splits at the first program's reply and final store. -/
theorem validHistory_bind (w : ℕ) (p : Prog σ α) (q : α → Prog σ β) (s : AddressSpaceStore ι) :
    (spec σ w).ValidHistory s ((spec σ w).clientHistory s (p.bind q)) ↔
      (spec σ w).ValidHistory s ((spec σ w).clientHistory s p) ∧
      (spec σ w).ValidHistory ((spec σ w).clientState s p)
        ((spec σ w).clientHistory ((spec σ w).clientState s p)
          (q ((spec σ w).clientResult s p))) := by
  simp only [client_simps]

/-- Unit-charge operation counts add across sequential bind at the intermediate store and reply. -/
theorem cost_bind (p : Prog σ α) (q : α → Prog σ β) (s : AddressSpaceStore ι) :
    cost (p.bind q) s = cost p s +
      cost (q ((spec σ 0).clientResult s p)) ((spec σ 0).clientState s p) := by
  simp only [cost, client_simps]

/-- Peak frontiers compose across sequential bind as the pointwise maximum of the two stages. -/
theorem peak_bind (p : Prog σ α) (q : α → Prog σ β) (s : AddressSpaceStore ι) (t : ι) :
    peak (p.bind q) s t =
      max (peak p s t)
        (peak (q ((spec σ 0).clientResult s p)) ((spec σ 0).clientState s p) t) := by
  induction p generalizing s with
  | pure a =>
    change peak (q a) s t = max (s t).frontier (peak (q a) s t)
    symm
    apply Nat.max_eq_right
    cases q a with
    | pure _ => exact le_rfl
    | liftBind _ _ => exact Nat.le_max_left _ _
  | liftBind o k ih =>
    change max (s t).frontier (peak ((k (step s o).2).bind q) (step s o).1 t) =
      max (max (s t).frontier (peak (k (step s o).2) (step s o).1 t))
        (peak (q ((spec σ 0).clientResult (step s o).1 (k (step s o).2)))
          ((spec σ 0).clientState (step s o).1 (k (step s o).2)) t)
    rw [ih]
    omega

/-- A store program never modifies any port whose mode forbids writing, without requiring history
admissibility. -/
theorem clientState_ro (w : ℕ) (p : Prog σ α) (s : AddressSpaceStore ι)
    {t : ι} (hro : (σ t).canWrite = false) :
    (spec σ w).clientState s p t = s t := by
  have hne {q : ι} (hq : (σ q).canWrite = true) : t ≠ q := by
    rintro rfl
    cases hro.symm.trans hq
  induction p generalizing s with
  | pure _ => rfl
  | liftBind o k ih =>
    refine (ih (step s o).2 (step s o).1).trans ?_
    cases o with
    | read _ _ | len _ | width _ => rfl
    | write _ hq _ _ => exact Function.update_of_ne (hne hq) _ _
    | grow _ hq => exact Function.update_of_ne (hne (AddressSpaceMode.canWrite_of_canGrow hq)) _ _
    | shrink _ hq =>
      exact Function.update_of_ne (hne (AddressSpaceMode.canWrite_of_canShrink hq)) _ _

/-- Capability weakening preserves the returned value of a store program. -/
theorem clientResult_weaken (hσ : σ₁ ≤ σ₂) (w : ℕ) (p : Prog σ₁ α) (s : AddressSpaceStore ι) :
    (spec σ₂ w).clientResult s (weaken hσ p) = (spec σ₁ w).clientResult s p := by
  induction p generalizing s with
  | pure _ => rfl
  | liftBind o _ ih => cases o <;> exact ih _ _

/-- Capability weakening preserves the final store of a store program. -/
theorem clientState_weaken (hσ : σ₁ ≤ σ₂) (w : ℕ) (p : Prog σ₁ α) (s : AddressSpaceStore ι) :
    (spec σ₂ w).clientState s (weaken hσ p) = (spec σ₁ w).clientState s p := by
  induction p generalizing s with
  | pure _ => rfl
  | liftBind o _ ih => cases o <;> exact ih _ _

/-- Capability weakening preserves history admissibility at every CPU width `w`. -/
theorem validHistory_weaken (hσ : σ₁ ≤ σ₂) (w : ℕ) (p : Prog σ₁ α) (s : AddressSpaceStore ι) :
    (spec σ₂ w).ValidHistory s ((spec σ₂ w).clientHistory s (weaken hσ p)) ↔
      (spec σ₁ w).ValidHistory s ((spec σ₁ w).clientHistory s p) := by
  induction p generalizing s with
  | pure _ => exact Iff.rfl
  | liftBind o _ ih => cases o <;> exact and_congr_right fun _ => ih _ _

/-- Capability weakening preserves unit-charge operation cost. -/
theorem cost_weaken (hσ : σ₁ ≤ σ₂) (p : Prog σ₁ α) (s : AddressSpaceStore ι) :
    cost (weaken hσ p) s = cost p s := by
  induction p generalizing s with
  | pure _ => rfl
  | liftBind o _ ih => cases o <;> exact congrArg (1 + ·) (ih _ _)

/-- Capability weakening preserves pointwise peak frontiers. -/
theorem peak_weaken (hσ : σ₁ ≤ σ₂) (p : Prog σ₁ α) (s : AddressSpaceStore ι) (t : ι) :
    peak (weaken hσ p) s t = peak p s t := by
  induction p generalizing s with
  | pure _ => rfl
  | liftBind o _ ih => cases o <;> exact congrArg (max _) (ih _ _)

end Laws

-- Boundary witness: width-free `step` vs. `valid` for cell-width-0 write and `w = 0` grow/shrink.
private example :
    let σ : AddressSpaceSig Unit := fun _ => .readWrite .full
    let sEmpty : AddressSpaceStore Unit := fun _ => ⟨0, 0, fun _ => 0⟩
    let sOne : AddressSpaceStore Unit := fun _ => ⟨0, 1, fun _ => 0⟩
    ¬valid (σ := σ) 1 sOne (.write () rfl 0 1) ∧
    (step (σ := σ) sOne (.write () rfl 0 1)).1 () = sOne () ∧
    ¬valid (σ := σ) 0 sEmpty (.grow () rfl) ∧
    ((step (σ := σ) sEmpty (.grow () rfl)).1 ()).frontier = 1 ∧
    ((step (σ := σ) sEmpty (.grow () rfl)).1 ()).mem 0 = 0 ∧
    (step (σ := σ) sEmpty (.grow () rfl)).2 = 0 ∧
    valid (σ := σ) 0 sOne (.shrink () rfl) ∧
    ((step (σ := σ) sOne (.shrink () rfl)).1 ()).frontier = 0 ∧
    ¬valid (σ := σ) 0 sEmpty (.shrink () rfl) ∧
    (step (σ := σ) sEmpty (.shrink () rfl)).1 () = sEmpty () := by
  intro _ sEmpty sOne
  have hnf : ¬Fits 0 1 := show ¬(1 < 2 ^ 0) by decide
  have h10 : ¬(1 ≤ 0) := Nat.not_succ_le_zero 0
  have h11 : 1 ≤ 1 := Nat.le_refl 1
  refine ⟨fun h => hnf (And.right h), ?_, hnf, ?_, ?_, rfl, h11, ?_, h10, ?_⟩
  all_goals simp only [step, sEmpty, sOne, Function.update_self,
    Cslib.WordRAM.AddressSpace.write?, Cslib.WordRAM.AddressSpace.push?,
    Cslib.WordRAM.AddressSpace.pop?, hnf, Cslib.WordRAM.fits_zero, h10, h11,
    and_false, ↓reduceIte, Option.getD_some, Option.getD_none, Nat.zero_add, Nat.sub_self]

end Cslib.DataStructure.WordRAM.AddressSpace.Store

end
