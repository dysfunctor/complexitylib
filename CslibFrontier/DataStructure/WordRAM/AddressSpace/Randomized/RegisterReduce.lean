/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.AddressSpace.Randomized.ObliviousSequence
public import CslibFrontier.DataStructure.WordRAM.AddressSpace.RegisterReduce

/-!
# Randomized 2-register reduction for three-address-space data structures

This module extends `CslibFrontier.DataStructure.WordRAM.AddressSpace.RegisterReduce` to randomized
three-address-space certificates by applying `DSSim.liftRand` and `DSSim.liftObliv` to `reduceDSSim`
and `reduceGrowDSSim`. It reduces both seed-coupled `Randomized.StateTransitionImpl` and
`Randomized.ObliviousSequenceImpl` certificates from `r` CPU registers to `2`, uniformly over
`resizeMode : ResizeMode`, together with `.full` variants that prepend `growZeroPrefix` to restore
the source `initFrontier`.

All four certificate reductions apply for every `r : ℕ` (including `r = 0`) and every
`initFrontier : ℕ` whenever `B` simulates `exactAdditive`, every operation of `B` has arity at most
`2`, and `w ≤ stateWidth`. They preserve `Seed`, `seedLaw`, `seedSlack`, `singleState` (for
`Randomized.StateTransitionImpl`), `Latent` and `S.Contract` (for
`Randomized.ObliviousSequenceImpl`), and all `.input`/`.output` fields definitionally. Expected-time
bounds are stated in `ℝ≥0∞`, so `⊤` step or initialization times are handled without extra
finiteness hypotheses.

## Main definitions

* `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceRandStateTransition`,
  `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceRandStateTransitionGrow`:
  `r`-to-`2` reductions for `Randomized.StateTransitionImpl`, parameterized by `resizeMode` and
  with entry prefix growth for `.full`.
* `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceObliviousSequence`,
  `Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce.reduceObliviousSequenceGrow`:
  `r`-to-`2` reductions for `Randomized.ObliviousSequenceImpl`, parameterized by `resizeMode` and
  with entry prefix growth for `.full`.
-/

public section

namespace Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce

open Cslib.WordRAM
open Cslib.WordRAM.AddressSpace.RegisterReduce (dilation)
open Cslib.WordRAM.RegisterReduce (exactAdditive)
open Cslib.DataStructure (StateTransitionSpec ObliviousSequenceSpec)

universe u v z

/-! ## Randomized `StateTransitionImpl` reduction -/

/-- Reduce a seed-coupled `Randomized.StateTransitionImpl` from `r` CPU registers to `2`, uniformly
over `resizeMode`, via `reduceDSSim` and `DSSim.liftRand`. Preserves `Seed`, `seedLaw`, `seedSlack`,
`singleState`, and all `.input`/`.output` fields definitionally, shifts `spaceBound`,
`peakSpaceBound`, `initFrontier`, and `initPeak` by `+ r`, scales potentials and costs by
`dilation`, and sets `initTime := (dilation : ℝ≥0∞) * C.initTime + (clearCost r : ℝ≥0∞)` and
`charge s o := dilation * C.charge s o + clearCost r`. -/
@[expose] noncomputable def reduceRandStateTransition {resizeMode : ResizeMode} {B : Basis}
    {r w stateWidth : ℕ} {P : DSCode resizeMode B r} {D : StateTransitionSpec.{u, v, z}}
    {s₀ : D.State} (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth) (C : Randomized.StateTransitionImpl P D w stateWidth s₀) :
    Randomized.StateTransitionImpl (reduceDSCode φ P) D w stateWidth s₀ :=
  (reduceDSSim φ hArity hwid P C.outWidth C.initFrontier C.initPeak C.initOutLen
    C.initInput).liftRand C dilation dilation (by simp [reduceDSSim]) (by simp [reduceDSSim])
    (fun h => h.of_le (Nat.le_add_right _ _))
    (fun _ _ _ _ _ _ h _ => ⟨h.of_le (Nat.le_add_right _ _), fun _ _ => trivial⟩)

/-- Variant of `reduceRandStateTransition` for `.full` resizable `.state` banks that allocates the
`r` zeroed prefix cells on entry via `growZeroPrefix`, restoring `initFrontier := C.initFrontier`
at expected initialization time
`(dilation : ℝ≥0∞) * C.initTime + ((growZeroCost r + clearCost r : ℕ) : ℝ≥0∞)`. -/
@[expose] noncomputable def reduceRandStateTransitionGrow {B : Basis} {r w stateWidth : ℕ}
    {P : DSCode .full B r} {D : StateTransitionSpec.{u, v, z}} {s₀ : D.State}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth) (C : Randomized.StateTransitionImpl P D w stateWidth s₀) :
    Randomized.StateTransitionImpl (reduceDSCodeGrow φ P) D w stateWidth s₀ :=
  (reduceGrowDSSim φ hArity hwid P C.outWidth C.initFrontier C.initPeak C.initOutLen
    C.initInput).liftRand C dilation dilation
    (by simp [reduceGrowDSSim, reduceDSSim]) (by simp [reduceGrowDSSim, reduceDSSim])
    (fun h => h.of_le (Nat.le_add_right _ _))
    (fun _ _ _ _ _ _ h _ => ⟨h.of_le (Nat.le_add_right _ _), fun _ _ => trivial⟩)

/-! ## Randomized `ObliviousSequenceImpl` reduction -/

/-- Reduce a `Randomized.ObliviousSequenceImpl` from `r` CPU registers to `2`, uniformly over
`resizeMode`, via `reduceDSSim` and `DSSim.liftObliv`. Preserves `Latent`, `S.Contract`, and all
`.input`/`.output` fields definitionally, shifts `spaceBound`, `peakSpaceBound`, `initFrontier`,
and `initPeak` by `+ r`, scales `initPotential` and costs by `dilation`, sets
`initTime := (dilation : ℝ≥0∞) * C.initTime + (clearCost r : ℝ≥0∞)` and
`charge o := dilation * C.charge o + clearCost r`, and sets `initInv ν'` to require
`HasZeroPrefix r t.data` for every `t ∈ ν'.support` together with `C.initInv` on
`ν'.map fun t => ⟨t.latent, dropBank r t.data⟩`. -/
@[expose] noncomputable def reduceObliviousSequence {resizeMode : ResizeMode} {B : Basis}
    {r w stateWidth : ℕ} {P : DSCode resizeMode B r} {S : ObliviousSequenceSpec.{u, v}}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth) (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S w stateWidth) :
    Randomized.ObliviousSequenceImpl.{u, v, z} (reduceDSCode φ P) S w stateWidth :=
  (reduceDSSim φ hArity hwid P C.outWidth C.initFrontier C.initPeak C.initOutLen
    C.initInput).liftObliv C dilation dilation (by simp [reduceDSSim]) (by simp [reduceDSSim])
    (fun h => h.of_le (Nat.le_add_right _ _))
    (fun _ _ hfit =>
      ⟨hfit.of_imp fun _ _ h => h.of_le (Nat.le_add_right _ _),
        fun _ _ _ _ _ _ _ _ _ => trivial⟩)

/-- Variant of `reduceObliviousSequence` for `.full` resizable `.state` banks that allocates the
`r` zeroed prefix cells on entry via `growZeroPrefix`, restoring `initFrontier := C.initFrontier`
at expected initialization time
`(dilation : ℝ≥0∞) * C.initTime + ((growZeroCost r + clearCost r : ℕ) : ℝ≥0∞)`. -/
@[expose] noncomputable def reduceObliviousSequenceGrow {B : Basis} {r w stateWidth : ℕ}
    {P : DSCode .full B r} {S : ObliviousSequenceSpec.{u, v}}
    (φ : exactAdditive.Simulates B) (hArity : ∀ f : B.Op, B.Arity f ≤ 2)
    (hwid : w ≤ stateWidth) (C : Randomized.ObliviousSequenceImpl.{u, v, z} P S w stateWidth) :
    Randomized.ObliviousSequenceImpl.{u, v, z} (reduceDSCodeGrow φ P) S w stateWidth :=
  (reduceGrowDSSim φ hArity hwid P C.outWidth C.initFrontier C.initPeak C.initOutLen
    C.initInput).liftObliv C dilation dilation
    (by simp [reduceGrowDSSim, reduceDSSim]) (by simp [reduceGrowDSSim, reduceDSSim])
    (fun h => h.of_le (Nat.le_add_right _ _))
    (fun _ _ hfit =>
      ⟨hfit.of_imp fun _ _ h => h.of_le (Nat.le_add_right _ _),
        fun _ _ _ _ _ _ _ _ _ => trivial⟩)

end Cslib.DataStructure.WordRAM.AddressSpace.RegisterReduce

end
