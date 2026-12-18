/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.S2P.GSTSDefeaters
import CslibFrontier.Computability.Complexity.Problems.SAT.Units
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.IntervalCases

/-!
# Tests for GSTS Deterministic and Randomized SAT / PSAT Defeaters

Verifies:
1. Exact definitional signature compatibility for `gsts_polyTime_triple_sat_and_psat_defeater`
   and `gsts_randomized_sat_defeater_of_SAT_notMem_BPP`.
2. Concrete multi-variable `pinCNF` length monotonicity, strict length growth, quadratic upper
   bound, and branching satisfiability / unsatisfiability witnesses.
3. Concrete `PSAT` positive and negative boundary witnesses.
4. Non-degenerate instantiations of the deterministic triple `SAT` / `PSAT` defeater and the
   split-coin `5 / 48` randomized `SAT` defeater on concrete polynomial-time candidates.
-/

namespace CslibFrontierTests.Computability.Complexity.Classes.S2P.GSTSDefeaters

open Cslib Finset Filter Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Exact headline signature checks -/

open scoped Classical in
example (hSAT : SAT ∉ P encCNF) :
    (∀ D : CNF ℕ → Bool, ComputableInPolyTime D encCNF encBool →
      ∃ (G : ℕ → CNF ℕ × (CNF ℕ × CNF ℕ)) (s : Polynomial ℕ),
        ComputableInPolyTime G encUnary (encProd encCNF (encProd encCNF encCNF)) ∧
        (∀ m, m ≤ (encCNF (G m).fst).length ∧ (encCNF (G m).fst).length ≤ s.eval m ∧
          m ≤ (encCNF (G m).snd.fst).length ∧ (encCNF (G m).snd.fst).length ≤ s.eval m ∧
          m ≤ (encCNF (G m).snd.snd).length ∧ (encCNF (G m).snd.snd).length ≤ s.eval m) ∧
        (∀ m, (∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧ D ψ ≠ decide (ψ ∈ SAT)) →
          D (G m).fst ≠ decide ((G m).fst ∈ SAT) ∨
          D (G m).snd.fst ≠ decide ((G m).snd.fst ∈ SAT) ∨
          D (G m).snd.snd ≠ decide ((G m).snd.snd ∈ SAT)) ∧
        ∃ᶠ m in atTop, D (G m).fst ≠ decide ((G m).fst ∈ SAT) ∨
          D (G m).snd.fst ≠ decide ((G m).snd.fst ∈ SAT) ∨
          D (G m).snd.snd ≠ decide ((G m).snd.snd ∈ SAT)) ∧
    ∀ D' : CNF ℕ × List Bool → Bool, ComputableInPolyTime D' encPSAT encBool →
      ∃ (G' : ℕ → (CNF ℕ × List Bool) × ((CNF ℕ × List Bool) × (CNF ℕ × List Bool)))
        (s : Polynomial ℕ),
        ComputableInPolyTime G' encUnary (encProd encPSAT (encProd encPSAT encPSAT)) ∧
        (∀ m, m ≤ (encPSAT (G' m).fst).length ∧ (encPSAT (G' m).fst).length ≤ s.eval m ∧
          m ≤ (encPSAT (G' m).snd.fst).length ∧ (encPSAT (G' m).snd.fst).length ≤ s.eval m ∧
          m ≤ (encPSAT (G' m).snd.snd).length ∧ (encPSAT (G' m).snd.snd).length ≤ s.eval m) ∧
        (∀ m, (∃ p : CNF ℕ × List Bool, (encPSAT p).length = m ∧ D' p ≠ decide (p ∈ PSAT)) →
          D' (G' m).fst ≠ decide ((G' m).fst ∈ PSAT) ∨
          D' (G' m).snd.fst ≠ decide ((G' m).snd.fst ∈ PSAT) ∨
          D' (G' m).snd.snd ≠ decide ((G' m).snd.snd ∈ PSAT)) ∧
        ∃ᶠ m in atTop, D' (G' m).fst ≠ decide ((G' m).fst ∈ PSAT) ∨
          D' (G' m).snd.fst ≠ decide ((G' m).snd.fst ∈ PSAT) ∨
          D' (G' m).snd.snd ≠ decide ((G' m).snd.snd ∈ PSAT) :=
  gsts_polyTime_triple_sat_and_psat_defeater hSAT

open scoped Classical in
example (hSAT : SAT ∉ BPP encCNF)
    (p : Polynomial ℕ) (V : CNF ℕ × List Bool → Bool)
    (hV : ComputableInPolyTime V encPSAT encBool) :
    ∃ (q s : Polynomial ℕ) (S : ℕ × List Bool → CNF ℕ),
      ComputableInPolyTime S (encProd encUnary Turing.MultiTapeTM.encBits) encCNF ∧
      (∀ m r, r.length = q.eval m →
        m ≤ (encCNF (S (m, r))).length ∧ (encCNF (S (m, r))).length ≤ s.eval m) ∧
      (∀ m, (∃ ψ : CNF ℕ, (encCNF ψ).length = m ∧
          2 ^ (p.eval m) ≤ 3 * ((univ : Finset (BitString (p.eval m))).filter fun rV =>
            V (ψ, List.ofFn rV) ≠ decide (ψ ∈ SAT)).card) →
        5 * 2 ^ (q.eval m) ≤ 48 * ((univ : Finset (BitString (q.eval m))).filter fun r =>
          let θ := S (m, List.ofFn r)
          2 ^ (p.eval (encCNF θ).length) <
            6 * ((univ : Finset (BitString (p.eval (encCNF θ).length))).filter fun rV =>
              V (θ, List.ofFn rV) ≠ decide (θ ∈ SAT)).card).card) ∧
      ∃ᶠ m in atTop,
        5 * 2 ^ (q.eval m) ≤ 48 * ((univ : Finset (BitString (q.eval m))).filter fun r =>
          let θ := S (m, List.ofFn r)
          2 ^ (p.eval (encCNF θ).length) <
            6 * ((univ : Finset (BitString (p.eval (encCNF θ).length))).filter fun rV =>
              V (θ, List.ofFn rV) ≠ decide (θ ∈ SAT)).card).card :=
  gsts_randomized_sat_defeater_of_SAT_notMem_BPP hSAT p V hV

/-! ### 2. Multi-variable `pinCNF` length and satisfiability witnesses -/

/-- Three-variable formula `(x₂ ∨ ¬x₅) ∧ (x₅ ∨ x₉) ∧ (¬x₂ ∨ ¬x₉)` with non-contiguous variable
indices: `pinCNF` fixes `[2, 5, 9]`, is satisfiable on `[true]` and `[true, true]`, unsatisfiable
on `[true, false]`, and strictly increases `encCNF` length within the quadratic bound. -/
example :
    let ψ : CNF ℕ :=
      [[(2, true), (5, false)], [(5, true), (9, true)], [(2, false), (9, false)]]
    ψ.distinctVars = [2, 5, 9] ∧
    ψ ∈ SAT ∧
    pinCNF ψ [true] ∈ SAT ∧
    pinCNF ψ [true, false] ∉ SAT ∧
    pinCNF ψ [true, true] ∈ SAT ∧
    (encCNF ψ).length < (encCNF (pinCNF ψ [true, true])).length ∧
    (encCNF (pinCNF ψ [true, true])).length ≤
      (encCNF ψ).length + (encCNF ψ).length * (8 * (encCNF ψ).length + 11) := by
  let ψ : CNF ℕ :=
    [[(2, true), (5, false)], [(5, true), (9, true)], [(2, false), (9, false)]]
  have hdv : ψ.distinctVars = [2, 5, 9] := by decide
  have hsat : ψ ∈ SAT := ⟨fun v => decide (v = 9), by decide⟩
  have ht : pinCNF ψ [true] ∈ SAT := ⟨fun v => decide (v = 2 ∨ v = 5), by decide⟩
  have htf : pinCNF ψ [true, false] ∉ SAT := by
    rintro ⟨σ, hσ⟩
    rw [pinCNF, hdv] at hσ
    cases h2 : σ 2 <;> cases h5 : σ 5 <;> cases h9 : σ 9 <;>
      simp [ψ, h2, h5, h9] at hσ
  have htt : pinCNF ψ [true, true] ∈ SAT := ⟨fun v => decide (v = 2 ∨ v = 5), by decide⟩
  have hstrict : (encCNF ψ).length < (encCNF (pinCNF ψ [true, true])).length := by
    have hpin : pinCNF ψ [true, true] = [[(2, true)], [(5, true)]] ++ ψ := by
      simp [pinCNF, hdv]
    rw [hpin, SAT.length_encCNF_append]
    have hpos : 0 < (encCNF [[(2, true)], [(5, true)]]).length := by decide
    omega
  exact ⟨hdv, hsat, ht, htf, htt, hstrict, (length_encCNF_pinCNF_bounds ψ [true, true]).2⟩

example :
    let ψ : CNF ℕ :=
      [[(2, true), (5, false)], [(5, true), (9, true)], [(2, false), (9, false)]]
    pinCNF ψ [true] ∈ SAT ↔
      pinCNF ψ [true, false] ∈ SAT ∨ pinCNF ψ [true, true] ∈ SAT :=
  pinCNF_mem_SAT_iff_or _ [true]

/-! ### 3. Concrete `PSAT` positive and negative boundary witnesses -/

/-- Two-variable XOR formula `(x₀ ∨ x₁) ∧ (¬x₀ ∨ ¬x₁)` exercising both sides of `PSAT`. -/
example :
    let ψ : CNF ℕ := [[(0, true), (1, true)], [(0, false), (1, false)]]
    (ψ, [true]) ∈ PSAT ∧ (ψ, [true, false]) ∈ PSAT ∧ (ψ, [true, true]) ∉ PSAT := by
  let ψ : CNF ℕ := [[(0, true), (1, true)], [(0, false), (1, false)]]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun i => decide (i = 0), fun i hi => ?_, by decide⟩
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    rfl
  · refine ⟨fun i => decide (i = 0), fun i hi => ?_, by decide⟩
    have hi2 : i < 2 := by simpa using hi
    interval_cases i <;> rfl
  · rintro ⟨σ, hpref, hev⟩
    have h0 : σ 0 = true := hpref 0 (by decide)
    have h1 : σ 1 = true := hpref 1 (by decide)
    simp only [CNF.eval_cons, CNF.eval_nil, Clause.eval_cons, Clause.eval_nil,
      Literal.eval_mk, h0, h1] at hev
    exact Bool.false_ne_true hev

/-! ### 4. Non-degenerate defeater witness instantiations -/

open scoped Classical in
/-- Instantiating `gsts_polyTime_triple_sat_and_psat_defeater` on `fun _ => false` (for `SAT`) at
`m₀ = (encCNF ψ).length` and on the prefix-emptiness decider `fun p => p.2.isEmpty` (for `PSAT`) at
the non-empty-prefix witness `(ψ, [false])` (`m₁ = (encPSAT (ψ, [false])).length`) produces
length-bounded refutation triples. -/
example (hSAT : SAT ∉ P encCNF) :
    let ψ : CNF ℕ :=
      [[(2, true), (5, false)], [(5, true), (9, true)], [(2, false), (9, false)]]
    let m₀ := (encCNF ψ).length
    let m₁ := (encPSAT (ψ, [false])).length
    let D_empty : CNF ℕ × List Bool → Bool := fun p => p.2.isEmpty
    (∃ (G : ℕ → CNF ℕ × (CNF ℕ × CNF ℕ)) (s : Polynomial ℕ),
      m₀ ≤ (encCNF (G m₀).fst).length ∧ (encCNF (G m₀).fst).length ≤ s.eval m₀ ∧
      m₀ ≤ (encCNF (G m₀).snd.fst).length ∧ (encCNF (G m₀).snd.fst).length ≤ s.eval m₀ ∧
      m₀ ≤ (encCNF (G m₀).snd.snd).length ∧ (encCNF (G m₀).snd.snd).length ≤ s.eval m₀ ∧
      ((G m₀).fst ∈ SAT ∨ (G m₀).snd.fst ∈ SAT ∨ (G m₀).snd.snd ∈ SAT)) ∧
    (∃ (G' : ℕ → (CNF ℕ × List Bool) × ((CNF ℕ × List Bool) × (CNF ℕ × List Bool)))
      (s : Polynomial ℕ),
      m₁ ≤ (encPSAT (G' m₁).fst).length ∧ (encPSAT (G' m₁).fst).length ≤ s.eval m₁ ∧
      m₁ ≤ (encPSAT (G' m₁).snd.fst).length ∧ (encPSAT (G' m₁).snd.fst).length ≤ s.eval m₁ ∧
      m₁ ≤ (encPSAT (G' m₁).snd.snd).length ∧ (encPSAT (G' m₁).snd.snd).length ≤ s.eval m₁ ∧
      (D_empty (G' m₁).fst ≠ decide ((G' m₁).fst ∈ PSAT) ∨
        D_empty (G' m₁).snd.fst ≠ decide ((G' m₁).snd.fst ∈ PSAT) ∨
        D_empty (G' m₁).snd.snd ≠ decide ((G' m₁).snd.snd ∈ PSAT))) := by
  let ψ : CNF ℕ :=
    [[(2, true), (5, false)], [(5, true), (9, true)], [(2, false), (9, false)]]
  have hsat : ψ ∈ SAT := ⟨fun v => decide (v = 9), by decide⟩
  obtain ⟨hDetSAT, hDetPSAT⟩ := gsts_polyTime_triple_sat_and_psat_defeater hSAT
  obtain ⟨G, s, -, hlen, htr, -⟩ := hDetSAT (fun _ => false) (ComputableInPolyTime.const false)
  let D_empty : CNF ℕ × List Bool → Bool := fun p => p.2.isEmpty
  have hD_empty : ComputableInPolyTime D_empty encPSAT encBool :=
    (ComputableInPolyTime.listIsEmpty' encBool).comp
      (ComputableInPolyTime.bitsToList.comp (ComputableInPolyTime.snd _ _))
  obtain ⟨G', s', -, hlen', htr', -⟩ := hDetPSAT D_empty hD_empty
  refine ⟨⟨G, s, ?_⟩, ⟨G', s', ?_⟩⟩
  · have hl := hlen (encCNF ψ).length
    have hdef := htr (encCNF ψ).length ⟨ψ, rfl, by simp [hsat]⟩
    refine ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2, ?_⟩
    simpa only [ne_eq, false_eq_decide_iff, not_not] using hdef
  · have hl := hlen' (encPSAT (ψ, [false])).length
    have hpsat : (ψ, [false]) ∈ PSAT := by
      refine ⟨fun v => decide (v = 9), ?_, by decide⟩
      intro i hi
      have hi0 : i = 0 := by
        simp at hi
        omega
      subst hi0
      rfl
    have herr : D_empty (ψ, [false]) ≠ decide ((ψ, [false]) ∈ PSAT) := by
      simp [D_empty, hpsat]
    have hdef := htr' (encPSAT (ψ, [false])).length ⟨(ψ, [false]), rfl, herr⟩
    exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2, hdef⟩

open scoped Classical in
/-- Instantiating `gsts_randomized_sat_defeater_of_SAT_notMem_BPP` on the concrete 1-coin fair
verifier `V (_, r) = r.getD 0 false` (which has error `1 / 2 ≥ 1 / 3` on every formula)
certifies the `5 / 48` error-finding density at `m₀ = (encCNF ψ).length`. -/
example (hSAT : SAT ∉ BPP encCNF) :
    let ψ : CNF ℕ :=
      [[(2, true), (5, false)], [(5, true), (9, true)], [(2, false), (9, false)]]
    let m₀ := (encCNF ψ).length
    let V : CNF ℕ × List Bool → Bool := fun p => p.2.getD 0 false
    ∃ (q s : Polynomial ℕ) (S : ℕ × List Bool → CNF ℕ),
      (∀ r, r.length = q.eval m₀ →
        m₀ ≤ (encCNF (S (m₀, r))).length ∧ (encCNF (S (m₀, r))).length ≤ s.eval m₀) ∧
      5 * 2 ^ (q.eval m₀) ≤ 48 * ((univ : Finset (BitString (q.eval m₀))).filter fun r =>
        let θ := S (m₀, List.ofFn r)
        2 ^ ((Polynomial.C 1).eval (encCNF θ).length) <
          6 * ((univ : Finset (BitString ((Polynomial.C 1).eval (encCNF θ).length))).filter
            fun rV => V (θ, List.ofFn rV) ≠ decide (θ ∈ SAT)).card).card := by
  let ψ : CNF ℕ :=
    [[(2, true), (5, false)], [(5, true), (9, true)], [(2, false), (9, false)]]
  have hsat : ψ ∈ SAT := ⟨fun v => decide (v = 9), by decide⟩
  let V : CNF ℕ × List Bool → Bool := fun p => p.2.getD 0 false
  have hV : ComputableInPolyTime V encPSAT encBool :=
    ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.snd encCNF encBits)
      (ComputableInPolyTime.const 0) false
  obtain ⟨q, s, S, -, hlen, htr, -⟩ :=
    gsts_randomized_sat_defeater_of_SAT_notMem_BPP hSAT (Polynomial.C 1) V hV
  refine ⟨q, s, S, fun r hr => hlen _ r hr, htr (encCNF ψ).length ⟨ψ, rfl, ?_⟩⟩
  generalize hpe : (Polynomial.C 1).eval (encCNF ψ).length = k
  have hk : k = 1 := by rw [← hpe, Polynomial.eval_C]
  subst hk
  have hmem : (fun _ : Fin 1 => false) ∈
      (univ : Finset (BitString 1)).filter fun rV =>
        V (ψ, List.ofFn rV) ≠ decide (ψ ∈ SAT) := by
    simp [V, hsat]
  have hpos : 1 ≤ ((univ : Finset (BitString 1)).filter fun rV =>
      V (ψ, List.ofFn rV) ≠ decide (ψ ∈ SAT)).card :=
    Finset.card_pos.2 ⟨_, hmem⟩
  omega

end CslibFrontierTests.Computability.Complexity.Classes.S2P.GSTSDefeaters
