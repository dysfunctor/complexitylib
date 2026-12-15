/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ContinuationOutput
import all CslibFrontier.Computability.Circuit.Encoding.Combinators

/-!
# Two serial continuations give the exact disjoint-input parallel code
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation

open Circuits Circuits.Boolean

/-- Place the first child on the first input interval. -/
def parallelLeft {n p : ℕ} (m : ℕ) (left : Circuit signature n p) :
    Circuit signature (n + m) p :=
  left.comp (Circuit.wiring signature (Fin.castAdd m))

/-- Keep all first-child gates and designate the second, untouched input interval. -/
def parallelRightFeed {n p : ℕ} (m : ℕ) (left : Circuit signature n p) :
    Circuit signature (n + m) m :=
  ⟨(parallelLeft m left).program, Wire.input ∘ Fin.natAdd n⟩

/-- The second continuation reads literal global input numbers, including when the first
child has already contributed gates. -/
theorem parallelRightFeed_output {n p m : ℕ} (left : Circuit signature n p) (i : Fin m) :
    ((parallelRightFeed m left).outputs i).toNat = n + i.val := by
  simp [parallelRightFeed, Function.comp_def, -Fin.natAdd_eq_addNat]

private theorem second_shift {n p m : ℕ} (left : Circuit signature n p) (j : ℕ) :
    Circuit.shiftCodeWire (n + m) (parallelLeft m left).code.1.length
      (Circuit.compCodeWire (n + m) (Circuit.wiring signature (Fin.natAdd n :
        Fin m → Fin (n + m))).code j) =
      Circuit.compCodeWire (n + m) (parallelRightFeed m left).code j := by
  rw [Circuit.compCodeWire_code, Circuit.compCodeWire_code]
  have hwire : (Circuit.wiring signature (Fin.natAdd n : Fin m → Fin (n + m))).outputs =
      (Wire.input ∘ Fin.natAdd n) := rfl
  have hsize : (parallelRightFeed m left).size = (parallelLeft m left).size := rfl
  have hp : (parallelLeft m left).code.1.length = (parallelLeft m left).size :=
    Program.length_code (parallelLeft m left).program
  rw [hwire, hp]
  by_cases h : j < m
  · have he : n + j < n + m := by omega
    simp only [Program.appendWireCode, h, ↓reduceDIte, Function.comp_apply, Wire.toNat_input,
      Fin.val_natAdd, Circuit.shiftCodeWire, he, ↓reduceIte, parallelRightFeed_output]
  · have he : n + j - m + m = n + j := by omega
    have hnorm : n + m + 0 + (j - m) = n + j := by omega
    have ho : ¬ n + j < n + m := by omega
    simp only [Program.appendWireCode, h, ↓reduceDIte, Circuit.size_wiring,
      hnorm, Circuit.shiftCodeWire, ho, ↓reduceIte, hsize]
    omega

/-- Run the left child, retain its gates, then run the right child on its untouched input
interval. Concatenating the two designated feeds gives exactly the original parallel code. -/
theorem parallel_continuations_code {n m p q : ℕ} (left : Circuit signature n p)
    (right : Circuit signature m q) :
    let a := parallelLeft m left
    let b := right.comp (parallelRightFeed m left)
    (left.parallel right).code = (b.code.1, a.code.2 ++ b.code.2) := by
  intro a b
  let rwiring := Circuit.wiring signature (Fin.natAdd n : Fin m → Fin (n + m))
  have hleft : (parallelRightFeed m left).code.1 = a.code.1 := rfl
  have hArity : ((left.comp (Circuit.wiring signature (Fin.castAdd m))).code) = a.code := rfl
  rw [Circuit.parallel, Circuit.code_append, hArity]
  change Circuit.appendCode (n + m) a.code (right.comp rwiring).code =
    ((right.comp (parallelRightFeed m left)).code.1, a.code.2 ++
      (right.comp (parallelRightFeed m left)).code.2)
  have sh : (Circuit.shiftCodeWire (n + m) a.code.1.length) ∘
      Circuit.compCodeWire (n + m) rwiring.code =
    Circuit.compCodeWire (n + m) (parallelRightFeed m left).code :=
    funext (second_shift left)
  have hr : rwiring.code.1 = [] := by simp [rwiring, Circuit.code_wiring]
  simp only [Circuit.code_comp, Circuit.appendCode, Circuit.compCode, hr,
    List.nil_append, List.map_map, Function.comp_def, hleft]
  have he (j : ℕ) := congrFun sh j
  simp only [Function.comp_apply] at he
  simp only [he]

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.DescriptorRelocation
