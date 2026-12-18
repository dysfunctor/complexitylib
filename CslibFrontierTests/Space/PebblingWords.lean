/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.PebblingWords
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Midpoint
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.SavitchWalk

/-!
# Tests: pebble configuration words in space

Concrete word tests for `diffIndex`, `ready`, `wordStep`, and table lookups/updates on the path
dependency map, plus a Savitch midpoint reachability composition on its moves.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SpacePebblingWords

open Cslib Cslib.Pebbling Cslib.Pebbling.Descending Turing.MultiTapeTM
  Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-- The path dependency map: index `i` has the single child `i - 1`, for every parameter. -/
private def pathChild (_ : ℕ) (i : ℕ) (_ : Fin 1) : ℕ := i - 1

/-! ### Concrete words -/

example : diffIndex [true, false, true] [true, true, true] = 1 := by decide
example : diffIndex [true, false] [true, false] = 2 := by decide

-- Index `2` is ready once `1` carries a pebble; the source `0` always is.
example : ready (pathChild 0) [false, true, false] 2 = true := by decide
example : ready (pathChild 0) [false, false, false] 2 = false := by decide
example : ready (pathChild 0) [false, false, false] 0 = true := by decide

-- Placing a pebble on the ready index `2`, within two pebbles; not within one.
example : wordStep (ready (pathChild 0)) 2 [false, true, false] [false, true, true] = true := by
  decide
example : wordStep (ready (pathChild 0)) 1 [false, true, false] [false, true, true] = false := by
  decide
-- Index `2` is not ready on the empty configuration; and two bits may not flip at once.
example : wordStep (ready (pathChild 0)) 3 [false, false, false] [false, false, true] = false := by
  decide
example : wordStep (ready (pathChild 0)) 3 [false, false, false] [true, true, false] = false := by
  decide

/-! ### Savitch midpoint composition on the path map -/

/-- The child of the path map, in space linear in its arguments. -/
private theorem pathChild_inSpace (a : Fin 1) :
    ComputableInSpaceWithOutput (fun (p, i) => pathChild p i a) (encProd encNat encNat) encNat
      fun q => (encProd encNat encNat q).length :=
  budget_natPred (snd _ _)

/-- A pebble bound one above the parameter, in space linear in it. -/
private theorem succ_inSpace :
    ComputableInSpaceWithOutput (fun p : ℕ => p + 1) encNat encNat fun p => (encNat p).length :=
  budget_natSucc (budget_id (.refl _))

/-- The space of a move on the path map with the parameter `p`, on the words `u` and `v`. -/
private def moveSpace : ℕ × List Bool × List Bool → ℕ := fun (p, u, v) =>
  (encProd encNat (encProd encBits encBits) (p, u, v)).length +
    (encProd encNat encNat (p, diffIndex u v)).length + (encNat p).length

/-- Savitch's midpoint recursion decides reachability along moves on the path map, in the space of
its frames plus that of one move test on words of the given width. -/
example {γ : Type} {encIn : γ ↪ List Bool} {par width depth : γ → ℕ} {src dst : γ → List Bool}
    {S : γ → ℕ} (hp : ComputableInSpaceWithOutput par encIn encNat S)
    (hw : ComputableInSpaceWithOutput width encIn encUnary S)
      (hd : ComputableInSpaceWithOutput depth encIn encNat S)
    (hu : ComputableInSpaceWithOutput src encIn encBits S)
      (hv : ComputableInSpaceWithOutput dst encIn encBits S)
    (hlen : ∀ x, (src x).length = width x ∧ (dst x).length = width x) :
    ComputableInSpaceWithOutput
      (fun x => Reachability.reach (wordStep (ready (pathChild (par x))) (par x + 1))
        (width x) (depth x) (src x) (dst x))
      encIn encBool fun x => S x + (depth x + 1) * (width x + Nat.log2 (depth x) + 1) +
        (6 * width x + 3 + (encIn x).length + S x +
          Reachability.edgeMax moveSpace (par x) (width x)) + Nat.log2 (encIn x).length := by
  let encQ := encProd (encProd encBits encBits) encIn
  have hidQ : ComputableInSpaceWithOutput (fun q : (List Bool × List Bool) × γ => q) encQ encQ
      fun q => (encQ q).length + S q.2 := budget_id (.of_le fun _ => Nat.le_add_right _ _)
  have hpq :
    ComputableInSpaceWithOutput (fun q : (List Bool × List Bool) × γ => par q.2) encQ encNat
      fun q => (encQ q).length + S q.2 := hp.comp (snd' (budget_id (.refl _)))
  have hctx := (wordStep_inSpace pathChild_inSpace succ_inSpace).comp
    (budget_prod hpq (budget_prod (fst' (fst' hidQ)) (snd' (fst' hidQ))))
  refine ComputableInSpaceWithOutput.reach
    (edge := fun x => wordStep (ready (pathChild (par x))) (par x + 1))
    hw hd hu hv hctx (fun x a b ha hb => ?_) hlen
  have h₁ := Reachability.le_edgeMax moveSpace (par x) ha hb
  have h₂ : moveSpace (par x, a, b) =
      (encProd encNat (encProd encBits encBits) (par x, a, b)).length +
        (encProd encNat encNat (par x, diffIndex a b)).length + (encNat (par x)).length := rfl
  simp only [encQ, length_encProd, encBits_apply, ha, hb] at h₂ ⊢
  omega

-- The stored value at an index, and the table cleared at it.
example : ([(3, [true]), (1, [false, true])].lookup 1).getD [] = [false, true] := by decide
example : ([(3, [true])].lookup 1).getD [] = [] := by decide
example : [(3, [true]), (1, [false, true])].filter (fun q => q.1 != 3) = [(1, [false, true])] := by
  decide

end CslibFrontierTests.SpacePebblingWords
