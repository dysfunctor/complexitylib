/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Defs
public import CslibFrontier.Computability.WordRAM.RegisterReduce.ExactAdditive

/-!
# Simulated exact additive operations for address-space word RAMs

This module lifts exact addition and non-underflowing subtraction from
`Cslib.WordRAM.RegisterReduce.exactAdditive` to `Cslib.WordRAM.AddressSpace.Op` along any
`Basis.Simulates` witness, together with their `Op.eval` lemmas. It is shared by
`CslibFrontier.Computability.WordRAM.AddressSpace.Adapter`,
`CslibFrontier.Computability.WordRAM.AddressSpace.Concat`, and
`CslibFrontier.Computability.WordRAM.AddressSpace.RegisterReduce`.

All declarations are universe-polymorphic in `ι : Type*`. This module is original library
infrastructure and does not formalize a cited theorem.

## Main definitions

* `Cslib.WordRAM.AddressSpace.exactAddOp`: simulated exact addition instruction `d ← a + b` for any
  basis simulating `exactAdditive`.
* `Cslib.WordRAM.AddressSpace.exactSubOp`: simulated exact non-underflowing subtraction instruction
  `d ← a - b` for any basis simulating `exactAdditive`.

## Main results

* `Cslib.WordRAM.AddressSpace.eval_exactAddOp`: evaluates `exactAddOp` when `x.regs a + x.regs b`
  fits in `w` bits.
* `Cslib.WordRAM.AddressSpace.eval_exactSubOp`: evaluates `exactSubOp` when `x.regs b ≤ x.regs a`
  and `x.regs a - x.regs b` fits in `w` bits.
-/

public section

namespace Cslib.WordRAM.AddressSpace

open Cslib.WordRAM.RegisterReduce (exactAdditive)

/-- Simulated exact addition instruction `d ← a + b` in any basis simulating `exactAdditive`. -/
@[expose] def exactAddOp {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}
    (φ : exactAdditive.Simulates B) (d a b : Fin r) : Op σ B r :=
  (Op.alu (B := exactAdditive) ⟨.bin .add, List.mem_cons_self⟩ d ![a, b]).mapSimulates φ

/-- Simulated exact non-underflowing subtraction instruction `d ← a - b` in any basis simulating
`exactAdditive`. -/
@[expose] def exactSubOp {ι : Type*} {σ : AddressSpaceSig ι} {B : Basis} {r : ℕ}
    (φ : exactAdditive.Simulates B) (d a b : Fin r) : Op σ B r :=
  (Op.alu (B := exactAdditive)
    ⟨.bin .sub, List.mem_cons_of_mem _ List.mem_cons_self⟩ d ![a, b]).mapSimulates φ

/-- Evaluate `exactAddOp` when `x.regs a + x.regs b` fits in `w` bits. -/
theorem eval_exactAddOp {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis}
    {r w : ℕ} (φ : exactAdditive.Simulates B) {d a b : Fin r} {x : Data ι r}
    (hfit : Fits w (x.regs a + x.regs b)) :
    (exactAddOp (σ := σ) φ d a b).eval w x = some (x.set d (x.regs a + x.regs b)) :=
  Op.eval_mapSimulates_of_some φ (Data.put_eq_some.mpr ⟨hfit, rfl⟩)

/-- Evaluate `exactSubOp` when `x.regs b ≤ x.regs a` and `x.regs a - x.regs b` fits in `w` bits. -/
theorem eval_exactSubOp {ι : Type*} [DecidableEq ι] {σ : AddressSpaceSig ι} {B : Basis}
    {r w : ℕ} (φ : exactAdditive.Simulates B) {d a b : Fin r} {x : Data ι r}
    (hle : x.regs b ≤ x.regs a) (hfit : Fits w (x.regs a - x.regs b)) :
    (exactSubOp (σ := σ) φ d a b).eval w x = some (x.set d (x.regs a - x.regs b)) :=
  Op.eval_mapSimulates_of_some φ <| by
    simp [Op.eval, exactAdditive, Basis.restrict, StandardOp.evalExact, Data.put, hle, hfit]

end Cslib.WordRAM.AddressSpace

end
