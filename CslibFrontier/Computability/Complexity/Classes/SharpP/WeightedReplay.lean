/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
public import CslibFrontier.Probability.AdaptiveWeights
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.SharpP.Products
import CslibFrontier.Computability.Complexity.Classes.SharpP.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# GapP weights for finite oracle replay

An instruction-indexed transcript supplies a Boolean reply at each machine instruction. Query
instructions use a GapP numerator, while local instructions assign zero weight to `true`.
Each pair of branch weights sums to a per-instance GapP denominator `D a`. Summing the accepting
transcript products gives an ordinary GapP function by uniform indexed products and uniform
Boolean sums. AWPP lowness uses the dyadic denominator `D a = 2 ^ R a`; the exact `SPP` and `LWPP`
simulations use `D a = 1` and a length-dependent product of targets.

## Main definitions

* `weightedReplay`: the accepting integer weight of a clocked native oracle computation.

## Main results

* `GapP.weightedReplay_mem`: polynomial-time input, a unary clock and a GapP denominator give
  ordinary GapP membership, uniformly for every GapP request numerator.
* `weightedReplay_map_exact`: exact evaluation of `weightedReplay` along any ring homomorphism
  `φ : ℤ →+* R` when query weights match the `φ (D a)`-scaled oracle indicator on short queries.
* `SharpPWithOracle.exists_clock_weightedReplay`: unified clocked `GapP` simulation of any
  `SharpPWithOracle` function along a ring homomorphism `φ : ℤ →+* R`.

## References

* [S. Fenner, *PP-Lowness and a Simple Definition of AWPP*][Fenner2003].
-/

@[expose] public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
  _root_.Turing.MultiTapePTM
open Probability.AdaptiveWeights Finset

variable {α : Type} {enc : α ↪ List Bool}
variable {k : ℕ} {Control Operation : Type} [DecidableEq Operation]

/-- Total accepting weight of the instruction-indexed replay tree with per-instance integer
denominator `D a`. Query instructions use the request numerator `H (a, w)`, while local
instructions assign zero weight to `true` and weight `D a` to the canonical padding bit
`false`. -/
def weightedReplay (machine : MultiTapePTM k Bool Control Operation)
    (input : α → List Bool) (T : α → ℕ) (D : α → ℤ) (H : α × List Bool → ℤ) (a : α) : ℤ :=
  acceptWeight (D a)
    (fun cfg => if (machine.pendingQuery cfg).isSome then H (a, machine.pendingRequest cfg) else 0)
    machine.replyStep (fun cfg => cfg.tapes.output.headD false) (T a)
    (FiniteConfig.init machine.initial (input a))

/-- A finite oracle computation with a GapP denominator and GapP request numerators has an
ordinary GapP accepting weight. The clock is computed in unary; no oracle closure axiom or
positivity assumption on the numerators is needed. -/
theorem GapP.weightedReplay_mem [Finite Control] [Finite Operation]
    (machine : MultiTapePTM k Bool Control Operation)
    {input : α → List Bool} {T : α → ℕ} {D : α → ℤ} {H : α × List Bool → ℤ}
    (hinput : Turing.MultiTapeTM.ComputableInPolyTime input enc encBits)
    (hT : Turing.MultiTapeTM.ComputableInPolyTime T enc encUnary)
    (hD : D ∈ GapP enc)
    (hH : H ∈ GapP (encProd enc encBits)) :
    weightedReplay machine input T D H ∈ GapP enc := by
  have _ := machine.replayPrefix_isQuery_pt
  have _ := machine.replayPrefix_pendingRequest_pt
  let p : (α × List Bool) × ℕ → ℤ := fun x =>
    let cfg := machine.replayPrefix (input x.1.1) x.1.2 x.2
    if (machine.pendingQuery cfg).isSome then H (x.1.1, machine.pendingRequest cfg) else 0
  have hp : p ∈ GapP (encProd (encProd enc encBits) encUnary) :=
    GapP.ite_mem (by polytime) (GapP.comp_mem hH (by polytime)) GapP.zero_mem
  have hdenom : (fun x : (α × List Bool) × ℕ => D x.1.1) ∈
      GapP (encProd (encProd enc encBits) encUnary) :=
    GapP.comp_mem hD (by polytime)
  have hfactor := GapP.ite_mem (c := fun x : (α × List Bool) × ℕ => x.1.2.getD x.2 false)
    (by polytime) hp (GapP.sub_mem' hdenom hp)
  have hprod := GapP.prod_range_mem hfactor
    (r := fun x : α × List Bool => x.2.length) (by polytime)
  have hmask : (fun x : α × List Bool =>
      if (machine.replayOutput (input x.1) x.2).headD false then (1 : ℤ) else 0) ∈
      GapP (encProd enc encBits) := GapP.ite_mem (by polytime) GapP.one_mem GapP.zero_mem
  convert GapP.sum_bits_mem (GapP.mul_mem hprod hmask) hT using 1
  funext a
  simp only [weightedReplay, acceptWeight_eq_sum, pathWeight_eq_prod]
  exact sum_congr rfl fun _ _ => rfl

open Classical in
/-- If `φ (H (a, w))` equals `φ (D a)` on members of `A` and `0` on nonmembers for every query `w`
of length strictly less than the clock `T a`, then `φ (weightedReplay machine input T D H a)` equals
`φ (D a) ^ T a` times the accepting indicator of the deterministic oracle computation. -/
theorem weightedReplay_map_exact {A : Set (List Bool)} {R : Type*} [Ring R] (φ : ℤ →+* R)
    (machine : MultiTapePTM k Bool Control Operation)
    (input : α → List Bool) (T : α → ℕ) (D : α → ℤ) (H : α × List Bool → ℤ) (a : α)
    (hw : ∀ w, w.length < T a → φ (H (a, w)) = if w ∈ A then φ (D a) else 0) :
    φ (weightedReplay machine input T D H a) =
      φ (D a) ^ T a * (if (OracleComp.interpret (m := Id) (languageOracle A)
        (machine.run (pure false) (fun op word => OracleComp.query (op, word))
          (T a) (input a))).headD false then 1 else 0) := by
  let g : List Bool → Bool := fun w => decide (w ∈ A)
  let p := fun cfg =>
    if (machine.pendingQuery cfg).isSome then H (a, machine.pendingRequest cfg) else 0
  let answer := fun cfg =>
    if (machine.pendingQuery cfg).isSome then g (machine.pendingRequest cfg) else false
  have hstep : (fun cfg => machine.replyStep cfg (answer cfg)) =
      machine.answerStep (fun q => [g q.2]) := funext (machine.replyStep_oracleBit g)
  have hp : ∀ i < T a,
      φ (p ((fun cfg => machine.replyStep cfg (answer cfg))^[i]
        (FiniteConfig.init machine.initial (input a)))) =
        if answer ((fun cfg => machine.replyStep cfg (answer cfg))^[i]
          (FiniteConfig.init machine.initial (input a))) then φ (D a) else 0 := by
    intro i hi
    dsimp only [p, answer, g]
    rw [hstep]
    set cfg := (machine.answerStep (fun q => [g q.2]))^[i]
      (FiniteConfig.init machine.initial (input a))
    by_cases hq : (machine.pendingQuery cfg).isSome
    · have hlen : (machine.pendingRequest cfg).length < T a :=
        (machine.length_pendingRequest_le
          (machine.spaceBound_iterate_answerStep g (input a) i)).trans_lt hi
      simp only [hq, ↓reduceIte, hw _ hlen, decide_eq_true_eq]
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, map_zero]
  rw [machine.interpret_run_pure_false, funext (languageOracle_apply A)]
  simpa only [weightedReplay, p, hstep, g] using
    map_acceptWeight_exact φ machine.replyStep (fun cfg => cfg.tapes.output.headD false)
      answer (T a) (FiniteConfig.init machine.initial (input a)) hp

/-- Every `c ∈ SharpPWithOracle A enc` admits a unary polynomial-time length-dependent clock
`τ : ℕ → ℕ` such that, for any `GapP` denominator `D` and `GapP` query numerator `H` (which may
depend on `τ`), some `g ∈ GapP enc` satisfies `φ (g a) = φ (D a) ^ τ (enc a).length * (c a : R)`
whenever `φ (H (a, w))` equals the `φ (D a)`-scaled indicator of `A` on all queries `w` of length
strictly less than `τ (enc a).length`. -/
theorem SharpPWithOracle.exists_clock_weightedReplay
    {A : Set (List Bool)} {c : α → ℕ} {R : Type*} [Ring R] (φ : ℤ →+* R)
    (hc : c ∈ SharpPWithOracle A enc) :
    ∃ τ : ℕ → ℕ, ComputableInPolyTime τ encUnary encUnary ∧
      ∀ {D : α → ℤ} {H : α × List Bool → ℤ},
        D ∈ GapP enc → H ∈ GapP (encProd enc encBits) →
          ∃ g ∈ GapP enc, ∀ a : α,
            (∀ w, w.length < τ (enc a).length →
              φ (H (a, w)) = open Classical in if w ∈ A then φ (D a) else 0) →
            φ (g a) = φ (D a) ^ τ (enc a).length * (c a : R) := by
  obtain ⟨p, V, ⟨program, hprogram, hV⟩, hc_eq⟩ := hc
  obtain ⟨k, m, machine, c₀, d₀, hrun⟩ := hprogram.exists_fin_run_pure_false
  let r : α → ℕ := fun a => p.eval (enc a).length
  let τ : ℕ → ℕ := fun n => c₀ * (2 * n + 1 + p.eval n + 1) ^ d₀
  have hr : ComputableInPolyTime r enc encUnary := by polytime [r]
  have hτ : ComputableInPolyTime τ encUnary encUnary := by polytime [τ]
  refine ⟨τ, hτ, fun {D H} hD hH => ?_⟩
  let F := weightedReplay machine (encProd enc encBits) (fun x => τ (enc x.1).length)
    (fun x => D x.1) (fun x => H (x.1.1, x.2))
  have hF : F ∈ GapP (encProd enc encBits) :=
    GapP.weightedReplay_mem machine (by fun_prop) (by polytime)
      (GapP.comp_mem hD (by fun_prop)) (GapP.comp_mem hH (by fun_prop))
  refine ⟨fun a => ∑ w : Fin (r a) → Bool, F (a, List.ofFn w), GapP.sum_bits_mem hF hr,
    fun a hw => ?_⟩
  have hF_eval (w : Fin (r a) → Bool) :
      φ (F (a, List.ofFn w)) =
        φ (D a) ^ τ (enc a).length * (if V (a, List.ofFn w) then 1 else 0) := by
    have hout : OracleComp.interpret (m := Id) (languageOracle A)
        (machine.run (pure false) (fun op word => OracleComp.query (op, word))
          (τ (enc a).length) (encProd enc encBits (a, List.ofFn w))) =
        encBool (V (a, List.ofFn w)) := by
      simpa only [τ, r, length_encProd, encBits_apply, List.length_ofFn, hV] using
        hrun (a, List.ofFn w) (languageOracle A)
    simpa only [F, hout, encBool_apply, List.headD_cons] using
      weightedReplay_map_exact (A := A) φ machine (encProd enc encBits)
        (fun x => τ (enc x.1).length) (fun x => D x.1) (fun x => H (x.1.1, x.2))
        (a, List.ofFn w) hw
  simp only [map_sum, hF_eval, ← mul_sum, hc_eq a, acceptCount, r, ← Finset.sum_boole]

end Cslib.Complexity
