/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.CodeDist

/-!
# Injective port embeddings for address-space word RAMs

This module transports address-space word-RAM execution along an injective port map `f : ι₁ → ι₂`
backed by pointwise capability inclusion `hle : ∀ i, σ₁ i ≤ σ₂ (f i)`, reusing `Op.mapPort` from
`CslibFrontier.Computability.WordRAM.AddressSpace.Defs` and `Atom.mapPort` and `Code.mapPort` from
`CslibFrontier.Computability.WordRAM.AddressSpace.Structured`.

Overlaying `x.addressSpaces` onto an arbitrary host store `base` via
`Function.extend f x.addressSpaces base` (`Data.embedPort f base x`) preserves every port outside
`Set.range f`, matches `Op.eval` exactly, and transports both `CodeExecPeak` and `CodeExecDist`
with zero step overhead and peak-frontier bound `embedPeak f base peak₁`.

All definitions and theorems are universe-polymorphic over `ι₁ : Type u` and `ι₂ : Type v`. This
module is original infrastructure and stays independent of `CslibFrontier.DataStructure`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.Data.embedPort`, `Cslib.WordRAM.AddressSpace.embedPeak`: overlay a
  machine state (using `Function.extend f x.addressSpaces base`) or peak-frontier vector onto a
  host `AddressSpaceStore` along `f`.

## Main results

* `Cslib.WordRAM.AddressSpace.Code.readsWidth_mapPort`: port reindexing preserves CPU-register-width
  reads exactly.
* `Cslib.WordRAM.AddressSpace.Op.eval_mapPort`: exact data-instruction evaluation commutation on
  embedded states for injective `f`.
* `Cslib.WordRAM.AddressSpace.CodeExecPeak.mapPort`: zero-overhead transport of deterministic
  structured execution preserving every host port outside `Set.range f`.
* `Cslib.WordRAM.AddressSpace.CodeExecDist.mapPort`: zero-overhead transport of distributional
  structured execution (including `loop_geometric`) preserving every host port outside
  `Set.range f`.
-/

public section

open scoped ENNReal

namespace Cslib.WordRAM.AddressSpace

universe u v

variable {ι₁ : Type u} {ι₂ : Type v} {σ₁ : AddressSpaceSig ι₁} {σ₂ : AddressSpaceSig ι₂}
variable {B : Basis} {r : ℕ}

/-! ## State and peak overlays -/

/-- Overlay `x.addressSpaces` onto host store `base` along `f`, keeping `x.regs` unchanged. -/
@[expose] noncomputable def Data.embedPort (f : ι₁ → ι₂) (base : AddressSpaceStore ι₂)
    (x : Data ι₁ r) : Data ι₂ r :=
  ⟨x.regs, Function.extend f x.addressSpaces base⟩

/-- Combine source peak bounds `peak₁` on `Set.range f` with the frontiers of `base` elsewhere. -/
@[expose] noncomputable def embedPeak (f : ι₁ → ι₂) (base : AddressSpaceStore ι₂)
    (peak₁ : ι₁ → ℕ) : ι₂ → ℕ :=
  Function.extend f peak₁ (fun j => (base j).frontier)

/-- `Data.embedPort f base` is injective whenever `f` is injective. -/
theorem Data.embedPort_injective {f : ι₁ → ι₂} (hf : f.Injective) (base : AddressSpaceStore ι₂) :
    (Data.embedPort (r := r) f base).Injective := by
  intro x y h
  refine Data.ext (congrArg (Data.regs (ι := ι₂)) h) (funext fun i => ?_)
  simpa only [Data.embedPort, hf.extend_apply] using
    congrFun (congrArg (Data.addressSpaces (ι := ι₂)) h) (f i)

/-- Reading an embedded peak vector at `f i` yields `peak₁ i` when `f` is injective. -/
@[simp] theorem embedPeak_apply_self {f : ι₁ → ι₂} (hf : f.Injective)
    (base : AddressSpaceStore ι₂) (peak₁ : ι₁ → ℕ) (i : ι₁) :
    embedPeak f base peak₁ (f i) = peak₁ i :=
  hf.extend_apply peak₁ (fun j => (base j).frontier) i

/-- Reading an embedded peak vector outside `Set.range f` recovers `(base j).frontier`. -/
theorem embedPeak_apply_notMem (f : ι₁ → ι₂) (base : AddressSpaceStore ι₂)
    (peak₁ : ι₁ → ℕ) {j : ι₂} (hj : j ∉ Set.range f) :
    embedPeak f base peak₁ j = (base j).frontier :=
  Function.extend_apply' peak₁ (fun j => (base j).frontier) j hj

private theorem embedPeak_frontier (f : ι₁ → ι₂) (base : AddressSpaceStore ι₂)
    (store₁ : AddressSpaceStore ι₁) :
    (fun j => (Function.extend f store₁ base j).frontier) =
      embedPeak f base (fun i => (store₁ i).frontier) :=
  funext fun _ => Function.apply_extend AddressSpace.frontier ..

private theorem embedPeak_max (f : ι₁ → ι₂) (base : AddressSpaceStore ι₂)
    (p₁ p₂ : ι₁ → ℕ) :
    (fun j => max (embedPeak f base p₁ j) (embedPeak f base p₂ j)) =
      embedPeak f base (fun i => max (p₁ i) (p₂ i)) := by
  funext j
  simp only [embedPeak, Function.extend]
  split_ifs <;> simp only [max_self]

private theorem embedPeak_mono (f : ι₁ → ι₂) (base : AddressSpaceStore ι₂)
    {p₁ p₂ : ι₁ → ℕ} (hp : ∀ i, p₁ i ≤ p₂ i) (j : ι₂) :
    embedPeak f base p₁ j ≤ embedPeak f base p₂ j := by
  simp only [embedPeak, Function.extend]
  split_ifs with h
  · exact hp h.choose
  · exact le_rfl

private theorem extend_frontier_le (f : ι₁ → ι₂) (base : AddressSpaceStore ι₂)
    {store₁ : AddressSpaceStore ι₁} {peakBound : ι₁ → ℕ}
    (hfr : ∀ i, (store₁ i).frontier ≤ peakBound i) (j : ι₂) :
    (Function.extend f store₁ base j).frontier ≤ embedPeak f base peakBound j :=
  (congrFun (embedPeak_frontier f base store₁) j).trans_le (embedPeak_mono f base hfr j)

/-! ## Syntax properties -/

/-- Port reindexing preserves whether a structured program reads the CPU register width. -/
@[simp] theorem Code.readsWidth_mapPort (f : ι₁ → ι₂) (hle : ∀ i, σ₁ i ≤ σ₂ (f i))
    (c : Code σ₁ B r) : (c.mapPort f hle).ReadsWidth ↔ c.ReadsWidth := by
  have hatom (a : Atom σ₁ B r) : (a.mapPort f hle).ReadsWidth ↔ a.ReadsWidth := by
    cases a with
    | op o => cases o <;> simp [Atom.mapPort, Op.mapPort, Atom.ReadsWidth, Op.ReadsWidth]
    | rand => rfl
  induction c <;>
    simp_all [Code.mapPort, Cslib.Program.Code.map, Code.ReadsWidth, or_and_right, exists_or]

/-! ## Execution transport -/

private theorem put_embedPort (f : ι₁ → ι₂) (base : AddressSpaceStore ι₂)
    (w : ℕ) (x : Data ι₁ r) (d : Fin r) (val : ℕ) :
    (x.embedPort f base).put w d val = (x.put w d val).map (Data.embedPort f base) := by
  unfold Data.put
  split_ifs <;> rfl

/-- Evaluating a port-reindexed data instruction on an embedded state commutes with `embedPort`. -/
theorem Op.eval_mapPort [DecidableEq ι₁] [DecidableEq ι₂]
    (f : ι₁ → ι₂) (hf : f.Injective) (hle : ∀ i, σ₁ i ≤ σ₂ (f i))
    (base : AddressSpaceStore ι₂) (w : ℕ) (o : Op σ₁ B r) (x : Data ι₁ r) :
    (o.mapPort f hle).eval w (x.embedPort f base) =
      (o.eval w x).map (Data.embedPort f base) := by
  cases o with
  | const d val => exact put_embedPort f base w x d val
  | copy d s => rfl
  | alu fn d args =>
    simp only [Op.mapPort, Op.eval, Data.embedPort]
    cases B.interp w fn (x.regs ∘ args) with
    | none => rfl
    | some val => exact put_embedPort f base w x d val
  | load d t a =>
    simp only [Op.mapPort, Op.eval, Data.embedPort, hf.extend_apply]
    cases (x.addressSpaces t).read? (x.regs a) with
    | none => rfl
    | some val => exact put_embedPort f base w x d val
  | store t _ _ _ | shrink t _ =>
    simp only [Op.mapPort, Op.eval, Data.embedPort, hf.extend_apply, Option.map_map]
    exact congrArg (Option.map · _)
      (funext fun bank => congrArg (Data.mk x.regs) (hf.extend_update _ _ t bank).symm)
  | grow d t _ =>
    by_cases hfit : Fits w ((x.addressSpaces t).frontier + 1)
    · simp only [Op.mapPort, Op.eval, Data.embedPort, hf.extend_apply, hfit, ↓reduceIte,
        Option.map_map]
      exact congrArg (Option.map · _) (funext fun bank => by
        simp only [Function.comp_apply, Data.embedPort, Data.set, Data.setAddressSpace,
          hf.extend_update])
    · simp [Op.mapPort, Op.eval, Data.embedPort, hf.extend_apply, hfit]
  | addressSpaceLen d t =>
    simpa only [Op.mapPort, Op.eval, Data.embedPort, hf.extend_apply] using
      put_embedPort f base w x d (x.addressSpaces t).frontier
  | addressSpaceWidth d t =>
    simpa only [Op.mapPort, Op.eval, Data.embedPort, hf.extend_apply] using
      put_embedPort f base w x d (x.addressSpaces t).width

/-- Lift a `CodeExecPeak` derivation along an injective port embedding `f`, keeping every port
outside `Set.range f` fixed at `base` with exact step bound `bound`. -/
theorem CodeExecPeak.mapPort [DecidableEq ι₁] [DecidableEq ι₂]
    (f : ι₁ → ι₂) (hf : f.Injective) (hle : ∀ i, σ₁ i ≤ σ₂ (f i))
    (base : AddressSpaceStore ι₂) {w bound : ℕ} {c : Code σ₁ B r} {x : Data ι₁ r}
    {post : Data ι₁ r → (ι₁ → ℕ) → Prop} (h : CodeExecPeak w c x post bound) :
    CodeExecPeak w (c.mapPort f hle) (x.embedPort f base)
      (fun y peak => ∃ y₁ peak₁, post y₁ peak₁ ∧
        y = y₁.embedPort f base ∧ peak = embedPeak f base peak₁) bound :=
  h.map (Atom.mapPort f hle) id (Data.embedPort f base) (embedPeak f base)
    (fun a => embedPeak_frontier f base a.addressSpaces) (embedPeak_max f base)
    (fun o _ _ he => ⟨o.mapPort f hle, rfl,
      (Op.eval_mapPort f hf hle base w o _).trans (congrArg (Option.map _) he)⟩)
    (fun _ _ => Iff.rfl)

/-- Lift a `CodeExecDist` derivation along an injective port embedding `f`, keeping every port
outside `Set.range f` fixed at `base` with identical peak mapping and expected step bound `T`. -/
theorem CodeExecDist.mapPort [DecidableEq ι₁] [DecidableEq ι₂]
    (f : ι₁ → ι₂) (hf : f.Injective) (hle : ∀ i, σ₁ i ≤ σ₂ (f i))
    (base : AddressSpaceStore ι₂) {w : ℕ} {c : Code σ₁ B r} {x : Data ι₁ r}
    {peakBound : ι₁ → ℕ} {T : ℝ≥0∞} {μ : PMF (Data ι₁ r)}
    (h : CodeExecDist w c x peakBound T μ) :
    CodeExecDist w (c.mapPort f hle) (x.embedPort f base)
      (embedPeak f base peakBound) T (μ.map (Data.embedPort f base)) := by
  have hemb := Data.embedPort_injective (r := r) hf base
  induction h with
  | of_codeExecPeak hd =>
    simpa only [PMF.pure_map] using CodeExecDist.of_codeExecPeak
      ((hd.mapPort f hf hle base).mono (fun _ _ ⟨_, _, ⟨hz, hpk⟩, hy, hpk'⟩ =>
        ⟨hy.trans (congrArg _ hz), fun j => hpk' ▸ embedPeak_mono f base hpk j⟩) le_rfl)
  | @rand dst src x₁ pk hfr hfit =>
    exact (CodeExecDist.rand (ι := ι₂) (σ := σ₂) (B := B)
      (dst := dst) (src := src) (x := x₁.embedPort f base) (peakBound := embedPeak f base pk)
      (extend_frontier_le f base hfr) hfit).congr_dist
      (PMF.map_comp (fun k : Fin (x₁.regs src + 1) => x₁.set dst k.val) _
        (Data.embedPort f base)).symm le_rfl
  | mono _ hT ih => exact ih.mono hT
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨_, _, hcont, hμ, hT⟩ := CodeExecDist.lift_bind hemb.injOn _ ih₂
    exact (ih₁.seq hcont).congr_dist hμ (by rw [hT])
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_iter hc _ _ ihb ihr =>
    obtain ⟨_, _, hcont, hμ, hT⟩ := CodeExecDist.lift_bind hemb.injOn _ ihr
    rw [← hμ, ← hT]
    exact .loop_iter hc ihb hcont
  | loopUntil_iter hc _ _ ihb ihr =>
    obtain ⟨_, _, hcont, hμ, hT⟩ := CodeExecDist.lift_bind hemb.injOn _ ihr
    rw [← hμ, ← hT]
    exact .loopUntil_iter hc ihb hcont
  | loop_geometric I Q hp_pos _ hB hinv hp_exit hfr hx ih_body =>
    exact (CodeExecDist.loop_geometric_map (Data.embedPort f base) (fun _ => True) I Q hemb.injOn
      (fun _ _ => Iff.rfl) hp_pos (fun z hI hc _ => ih_body z hI hc)
      (fun z hI hc _ => hB z hI hc) (fun z hI hc _ => hinv z hI hc)
      (fun _ _ _ _ _ _ => trivial) (fun z hI hc _ => hp_exit z hI hc)
      (fun hc => extend_frontier_le f base (hfr hc)) hx trivial).1

end Cslib.WordRAM.AddressSpace

end
