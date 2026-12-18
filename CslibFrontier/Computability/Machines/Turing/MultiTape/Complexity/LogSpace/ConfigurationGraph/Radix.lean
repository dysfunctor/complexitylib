/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Foundations.Data.Nat.Radix
import CslibFrontier.Tactic.Space

/-!
# Fixed tuples of radix registers

The number of registers and their enumeration are fixed independently of the input. Packing and
reading a fixed digit therefore require only finitely many binary additions, multiplications,
divisions and remainders. The radix itself remains an ordinary binary argument.

The pure operations and their recovery/capacity results live in `Cslib.Radix`, in the module
`CslibFrontier.Foundations.Data.Nat.Radix`.

## Main results

* `Turing.MultiTapeNTM.ConfigurationGraph.digit_inSpace`: fixed-position digit extraction.
* `Turing.MultiTapeNTM.ConfigurationGraph.component_inSpace`: finite-tuple component extraction.
* `Turing.MultiTapeNTM.ConfigurationGraph.pack_inSpace`: finite-tuple packing.
-/

public section

namespace Turing.MultiTapeNTM.ConfigurationGraph

variable {ι : Type} [Fintype ι]

open MultiTapeTM ComputableInSpaceWithOutput

/-- Reading a fixed digit uses linear space in the binary radix and packed value. -/
theorem digit_inSpace (i : ℕ) :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => Cslib.Radix.digit p.1 p.2 i)
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length := by
  induction i <;> space [Cslib.Radix.digit]

/-- Reading any one fixed component is a native deterministic linear-space routine. -/
theorem component_inSpace (i : ι) :
    ComputableInSpaceWithOutput (fun p : ℕ × ℕ => Cslib.Radix.component p.1 p.2 i)
      (encProd encNat encNat) encNat fun p => (encProd encNat encNat p).length :=
  digit_inSpace (Fintype.equivFin ι i).val

/-- Packing a fixed tuple of computed components preserves a common space budget. -/
theorem pack_inSpace {α : Type} {enc : α ↪ List Bool} {S : α → ℕ} {B : α → ℕ}
    {f : α → ι → ℕ} (hB : ComputableInSpaceWithOutput B enc encNat S)
    (hf : ∀ i, ComputableInSpaceWithOutput (fun a => f a i) enc encNat S) :
    ComputableInSpaceWithOutput (fun a => Cslib.Radix.pack (B a) (f a)) enc encNat S := by
  refine ((List.rec (motive := fun l : List ι =>
      ComputableInSpaceWithOutput (fun a => Nat.ofDigits (B a) (l.map (f a))) enc encNat S)
    (by space [List.map, Nat.ofDigits]) (fun i l ih => by
      have := hf i
      simp only [List.map_cons, Nat.ofDigits_cons]
      space)) (List.ofFn (Fintype.equivFin ι).symm)).of_enc_eq fun a => by
    simp [Cslib.Radix.pack, List.map_ofFn, Function.comp_def]

end Turing.MultiTapeNTM.ConfigurationGraph
