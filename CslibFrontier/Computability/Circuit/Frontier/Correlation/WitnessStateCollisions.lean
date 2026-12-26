/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.StateThinning
import CslibFrontier.Foundations.Data.Set.Card

/-!
# Witness collisions on a frontier cut

An accepting hidden witness determines one assignment to the wires crossing a circuit cut. The
feasible cut states are exactly the image of this map. Consequently, if every cut state has at
most `q` accepting preimages, then the accepting-witness count is at most `q` times the number of
distinct feasible states.

Combining this counting bridge with state thinning gives a circuit-level correlation theorem.
It replaces the direct state-density premise by two witness-side premises: sufficiently many
accepting witnesses and a bound on how many of them collide on one crossing state. This is useful
when witness multiplicity is visible in the circuit application but distinct frontier states are
not counted directly.

The image and fiber-counting ingredients are standard. Their circuit/state-thinning packaging is
original here.

## Main results

* `Cslib.Circuits.Frontier.ncard_witnesses_le_collision_mul_feasibleCutStates`: a bounded-fiber
  counting bridge from witnesses to distinct feasible states.
* `Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_witnessStateCollisionThinning`: an exact
  average hypergeometric bound that charges the varying witness count on each visible input.
* `Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_witnessStateCollisions`: the resulting
  state-thinning correlation bound for hidden-witness circuits.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix

universe v

variable {σ : Signature.{v}} {n k : ℕ}

open Classical in
/-- If at most `q` accepting witnesses induce any one crossing state, then the number of accepting
witnesses is at most `q` times the number of distinct feasible states. The statement includes
`q = 0`; in that case the collision hypothesis forces the accepting-witness set to be empty. -/
theorem ncard_witnesses_le_collision_mul_feasibleCutStates
    (c : Circuit σ (n + k) 1) (I : Interpretation σ Bool) (Acc : Set Bool)
    (L : Set (Compiler.Vertex c)) (x : Fin n → Bool) (q : ℕ)
    (hcollision : ∀ s, {y : Fin k → Bool |
      c.eval I (Fin.append x y) 0 ∈ Acc ∧ witnessCutState c I L x y = s}.ncard ≤ q) :
    {y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard ≤
      q * ((Compiler.hiddenNetwork c I fun _ => Acc).feasibleCutStates L x).ncard := by
  rw [feasibleCutStates_hiddenNetwork_eq_image_witnessCutState]
  exact Set.ncard_le_mul_ncard_image (toFinite _) _ q fun s _ => hcollision s

open Classical in
/-- **Exact average collision-thinning bound.** Suppose at most `q` accepting witnesses induce
any one state on the cut. For each visible input, divide its accepting-witness count by `q`; this
is a certified lower bound on its number of distinct feasible states. The approximation term is
therefore the average hypergeometric probability of missing that input-dependent lower bound.

Unlike the uniform-density corollary below, this theorem keeps inputs with many and few witnesses
separate and can exploit any distributional witness-spread estimate. The statement also covers
`q = 0`: the collision premise then forces every accepting-witness set to be empty, and Lean's
natural-number division convention makes the displayed lower bound zero. -/
theorem abs_correlation_quadForm_le_of_witnessStateCollisionThinning
    (c : Circuit σ (n + k) 1) (I : Interpretation σ Bool) (Acc : Set Bool)
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    {q d : ℕ}
    (hcollision : ∀ x s, {y : Fin k → Bool |
      c.eval I (Fin.append x y) 0 ∈ Acc ∧ witnessCutState c I L x y = s}.ncard ≤ q)
    (hdK : d ≤ 2 ^ ((Compiler.graph c).edgeCut L).ncard) :
    let C : ℝ := Fintype.card (Fin n → Bool)
    let H : ℝ := ∑ x, if ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc then
      (((2 ^ ((Compiler.graph c).edgeCut L).ncard -
        {y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard / q).choose d : ℕ) : ℝ)
      else 0
    |correlation {x | BitString.quadForm Q x}
      {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| * C ≤
        2 * H / (((2 ^ ((Compiler.graph c).edgeCut L).ncard).choose d : ℕ) : ℝ) +
          √((2 : ℝ) ^ d / 2 ^ (Q + Qᵀ).cutRank
            ((Compiler.hiddenNetwork c I fun _ => Acc).readIn L)) * C := by
  classical
  intro C H
  let N := Compiler.hiddenNetwork c I fun _ => Acc
  have hthin := N.abs_correlation_quadForm_le_of_stateThinning L Q hdK
  dsimp only at hthin
  simp only [N, Compiler.hiddenNetwork_toMultigraph, Compiler.accepted_hiddenNetwork,
    Fin.forall_fin_one, Set.mem_ofPred_eq] at hthin
  refine hthin.trans (add_le_add ?_ le_rfl)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun x _ => ?_
  split_ifs
  · exact Nat.cast_le.mpr (Nat.choose_le_choose d (Nat.sub_le_sub_left
      (Nat.div_le_of_le_mul (ncard_witnesses_le_collision_mul_feasibleCutStates
        c I Acc L x q (hcollision x))) _))
  · exact le_rfl

/-- **Witness-state-collision thinning bound.** Suppose every accepted visible input has at least
`q * u` accepting witnesses and at most `q` of those witnesses induce any one state on the cut.
Then it realizes at least `u` distinct feasible cut states, so retaining `d` states gives the
state-thinning error `2 exp (-u d / 2^w)` and rank residual `sqrt (2^d / 2^rho)`.

Unlike bounded ambiguity, this result benefits from many accepting witnesses when they spread
across the cut. The hypotheses are conditional: a separate circuit application must prove the
lower witness count and the per-state collision cap. -/
theorem abs_correlation_quadForm_le_of_witnessStateCollisions
    (c : Circuit σ (n + k) 1) (I : Interpretation σ Bool) (Acc : Set Bool)
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    {q u : ℕ}
    (hwitness : ∀ x, (∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc) →
      q * u ≤ {y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard)
    (hcollision : ∀ x s, {y : Fin k → Bool |
      c.eval I (Fin.append x y) 0 ∈ Acc ∧ witnessCutState c I L x y = s}.ncard ≤ q)
    (d : ℕ) :
    |correlation {x | BitString.quadForm Q x}
      {x | ∃ y : Fin k → Bool, c.eval I (Fin.append x y) 0 ∈ Acc}| ≤
        2 * Real.exp (-((u : ℝ) * d / 2 ^ ((Compiler.graph c).edgeCut L).ncard)) +
          √((2 : ℝ) ^ d / 2 ^ (Q + Qᵀ).cutRank
            ((Compiler.hiddenNetwork c I fun _ => Acc).readIn L)) := by
  let N := Compiler.hiddenNetwork c I fun _ => Acc
  have hspread : ∀ x, x ∈ N.accepted → u ≤ (N.feasibleCutStates L x).ncard := by
    simp only [N, Compiler.accepted_hiddenNetwork, Fin.forall_fin_one, Set.mem_ofPred_eq]
    intro x hx
    have hcount := ncard_witnesses_le_collision_mul_feasibleCutStates c I Acc L x q (hcollision x)
    have hpos : 0 < {y : Fin k → Bool | c.eval I (Fin.append x y) 0 ∈ Acc}.ncard :=
      (Set.ncard_pos (toFinite _)).mpr hx
    exact Nat.le_of_mul_le_mul_left ((hwitness x hx).trans hcount)
      (Nat.pos_of_mul_pos_right (hpos.trans_le hcount))
  have h := N.abs_correlation_quadForm_le_of_stateDensity L Q hspread d
  simpa only [N, Compiler.hiddenNetwork_toMultigraph, Compiler.accepted_hiddenNetwork,
    Fin.forall_fin_one] using h

end Cslib.Circuits.Frontier
