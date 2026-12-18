/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.Declared
public import CslibFrontier.Computability.Complexity.FineGrained.LocalMapCounting
public import CslibFrontier.Computability.Complexity.Problems.Graph.CountingCNF
public import CslibFrontier.Computability.Complexity.Problems.SAT.Declared
public import CslibFrontier.Computability.Complexity.Problems.SetSplitting
public import CslibFrontier.Logics.Propositional.CSP.ToOneHotCNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Preprocess
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.PolyTime.CNF.DeclaredInput
import CslibFrontier.Computability.PolyTime.CSP.OneHot
import CslibFrontier.Tactic.PolyTime

/-!
# Runtime transfers and polynomial-time bounded-width CNF counting compilations

This module connects the six bounded-width CNF counting encodings to polynomial-time machine
certificates and conditional exponential/subexponential runtime transfers:

1. **General conditional runtime transfer** (`CountingTransfer.transfer_declaredCounter`,
   `CountingTransfer.declaredCounter_of_modelCounter`): any declared `k`-CNF counter (or plain
   `(max k 2)`-CNF model counter via tautology variable padding `CNF.padDeclaredVars`) running in
   time `2 ^ E N * poly(|x|)` and polynomial space transfers along any polynomial-time compilation
   `g : α → DeclaredCNF` satisfying `(g x).numVars ≤ C * μ x + D` under a polynomial-time guard.
2. **Polynomial-time bounded one-hot CSP compilation**
   (`CSP.computableInPolyTime_toOneHotDeclaredCNF_of_forall`,
   `CSP.computableInPolyTime_toOneHotDeclaredCNF_of_finite`): compiles a finite-domain CSP over
   `Fin q` of arity `≤ k` on `N` declared variables into an equivalent CNF formula on `q * N`
   variables of clause width `≤ max q (max k 2)` (`Cslib.Complexity.CSP.toOneHotDeclaredCNF`).
3. **Explicit assignment bijection for constant-locality Boolean maps**
   (`LocalMap.preimageDeclaredEquiv`): pairs `LocalMap.toDeclaredCNF` with an explicit bijection
   between declared-range satisfying assignments and `n`-bit preimages.
4. **Six conditional counting runtime transfers**:
   independent sets (`width = 2`, parameter `|V|`), proper `q`-colourings (`width = max q 2`,
   parameter `|V|`), general-graph perfect matchings (`width = 3`, parameter `|V| + |E|`),
   fixed-arity finite-domain `#CSP` via one-hot encoding (`width = max q (max k 2)`, parameter `N`),
   `#k-SetSplitting` (`width = k`, parameter `|U|`), and constant-locality Boolean map preimage
   counting (`width = k`, parameter `numVars`).

## Main definitions

* `Cslib.Logic.PL.CNF.padDeclaredVars`: width-`2` tautology padding fixing `numVars = N`.
* `Cslib.Complexity.CSP.toOneHotDeclaredCNF`: declared-variable one-hot CNF compilation
  `DeclaredCSP Rel → DeclaredCNF`.
* `Cslib.Complexity.LocalMap.preimageDeclaredEquiv`: explicit preimage bijection for
  `LocalMap.toDeclaredCNF`.

## Main results

* `Cslib.Complexity.CountingTransfer.transfer_declaredCounter`,
  `Cslib.Complexity.CountingTransfer.declaredCounter_of_modelCounter`: general conditional
  counting runtime and polynomial-space transfers.
* `Cslib.Complexity.CSP.computableInPolyTime_toOneHotDeclaredCNF_of_forall`,
  `Cslib.Complexity.CSP.computableInPolyTime_toOneHotDeclaredCNF_of_finite`: polynomial-time
  one-hot CSP compilation.
* `Cslib.Complexity.CountingTransfer.exists_indepSetCounter_of_declaredCounter`,
  `Cslib.Complexity.CountingTransfer.exists_coloringCounter_of_declaredCounter`,
  `Cslib.Complexity.CountingTransfer.exists_perfectMatchingCounter_of_declaredCounter`,
  `Cslib.Complexity.CountingTransfer.exists_oneHotCSPCounter_of_declaredCounter`,
  `Cslib.Complexity.CountingTransfer.exists_setSplittingCounter_of_declaredCounter`,
  `Cslib.Complexity.CountingTransfer.exists_localMapPreimageCounter_of_declaredCounter`:
  conditional runtime transfers for all six counting encodings.

## References

* [M. Cygan et al., *Parameterized Algorithms*][CyganEtAl2015]
* [G. S. Tseitin, *On the complexity of derivation in propositional calculus*][Tseitin1983]
* [L. G. Valiant, *The complexity of computing the permanent*][Valiant1979]
-/

public section

namespace Cslib.Logic.PL

/-! ### Tautology variable padding for declared-variable CNF formulas -/

namespace CNF

/-- Prepend width-`2` tautology clauses `(v ∨ ¬v)` for all `v < N` so that every declared variable
occurs explicitly without changing truth values on any assignment. -/
@[expose] def padDeclaredVars (N : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  ((List.range N).map fun v => [(v, true), (v, false)]) ++ φ

@[simp]
theorem eval_padDeclaredVars (N : ℕ) (φ : CNF ℕ) (σ : ℕ → Bool) :
    (padDeclaredVars N φ).eval σ = φ.eval σ := by
  have htaut : CNF.eval σ ((List.range N).map fun v => [(v, true), (v, false)]) = true :=
    List.all_eq_true.mpr fun c hc => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
      cases σ v <;> simp [Clause.eval, Literal.eval]
  rw [padDeclaredVars, CNF.eval_append, htaut, Bool.true_and]

theorem length_clause_padDeclaredVars_le {k N : ℕ} {φ : CNF ℕ}
    (hφ : ∀ cl ∈ φ, cl.length ≤ k) {cl : Clause ℕ} (hcl : cl ∈ padDeclaredVars N φ) :
    cl.length ≤ max k 2 := by
  rcases List.mem_append.mp hcl with hcl | hcl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcl
    exact le_max_right k 2
  · exact (hφ cl hcl).trans (le_max_left k 2)

theorem vars_padDeclaredVars_toFinset {N : ℕ} {φ : CNF ℕ}
    (hsub : φ.vars.toFinset ⊆ Finset.range N) :
    (padDeclaredVars N φ).vars.toFinset = Finset.range N := by
  ext v
  simp only [padDeclaredVars, CNF.vars, List.flatten_append, List.map_append, List.mem_toFinset,
    List.mem_append, Finset.mem_range]
  refine ⟨?_, fun hv => Or.inl (by
    simp only [List.mem_map, List.mem_flatten]
    exact ⟨(v, true), ⟨[(v, true), (v, false)], ⟨v, List.mem_range.mpr hv, rfl⟩,
      List.mem_cons_self⟩, rfl⟩)⟩
  rintro (hv | hv)
  · simp only [List.mem_map, List.mem_flatten] at hv
    obtain ⟨_, ⟨_, ⟨u, hu, rfl⟩, hl⟩, rfl⟩ := hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> exact List.mem_range.mp hu
  · exact Finset.mem_range.mp (hsub (List.mem_toFinset.mpr hv))

theorem numVars_padDeclaredVars {N : ℕ} {φ : CNF ℕ}
    (hsub : φ.vars.toFinset ⊆ Finset.range N) :
    (padDeclaredVars N φ).numVars = N := by
  rw [CNF.numVars, vars_padDeclaredVars_toFinset hsub, Finset.card_range]

theorem modelCount_padDeclaredVars {N : ℕ} {φ : CNF ℕ}
    (hsub : φ.vars.toFinset ⊆ Finset.range N) :
    (padDeclaredVars N φ).modelCount = φ.modelCountOn (Finset.range N) := by
  rw [← CNF.modelCountOn_vars, vars_padDeclaredVars_toFinset hsub]
  simp only [CNF.modelCountOn, eval_padDeclaredVars]

end CNF

end Cslib.Logic.PL

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM SubexponentialSAT


/-! ### Row 6 explicit assignment bijection -/

/-- Explicit bijection between declared-range satisfying assignments of `LocalMap.toDeclaredCNF k q`
and `n`-bit preimages of `q.2` under `q.1` when `q.1.Valid k = true`. -/
@[expose] def LocalMap.preimageDeclaredEquiv {k : ℕ} {q : LocalMap × List Bool}
    (hq : q.1.Valid k = true) :
    {σ : Finset.range q.1.numVars → Bool //
      (LocalMap.toDeclaredCNF k q).formula.eval
        (fun v => if hv : v ∈ Finset.range q.1.numVars then σ ⟨v, hv⟩ else false) = true} ≃
      {σ : Finset.range q.1.numVars → Bool //
        q.1.eval (fun v => if hv : v ∈ Finset.range q.1.numVars then σ ⟨v, hv⟩ else false) =
          q.2} :=
  Equiv.subtypeEquivRight fun σ => by
    rw [LocalMap.eval_toDeclaredCNF, hq, Bool.true_and, decide_eq_true_eq]

/-! ### Row 4 polynomial-time one-hot CSP compilation -/

namespace CSP

variable {Rel : Type}

open Cslib.Logic.PL.CSP ComputableInPolyTime

/-- Declared-variable one-hot CNF compilation `⟨x.numVars * q, toOneHotCNFBounded ...⟩`. -/
@[expose] def toOneHotDeclaredCNF (q k : ℕ) (sem : Rel → List (Fin q) → Bool)
    (x : DeclaredCSP Rel) : DeclaredCNF where
  numVars := x.numVars * q
  formula := toOneHotCNFBounded q k x.numVars x.formula sem

theorem modelCountOn_toOneHotDeclaredCNF {q k : ℕ} (hq : 0 < q)
    (sem : Rel → List (Fin q) → Bool) {x : DeclaredCSP Rel}
    (hv : validDeclaredCSP k x.numVars x.formula = true) :
    letI : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
    (toOneHotDeclaredCNF q k sem x).formula.modelCountOn
        (Finset.range (toOneHotDeclaredCNF q k sem x).numVars) =
      x.formula.modelCountOn sem (Finset.range x.numVars) :=
  modelCountOn_toOneHotCNFBounded hq sem hv

/-- Compiling `x : DeclaredCSP Rel` to `toOneHotDeclaredCNF q k sem x` is polynomial-time whenever
`fun R => sem R ts` is polynomial-time on tuples of length `≤ k`. -/
theorem computableInPolyTime_toOneHotDeclaredCNF_of_forall (encRel : Rel ↪ List Bool) (q k : ℕ)
    (sem : Rel → List (Fin q) → Bool)
    (hsem : ∀ ts : List (Fin q), ts.length ≤ k →
      ComputableInPolyTime (fun R : Rel => sem R ts) encRel encBool) :
    ComputableInPolyTime (toOneHotDeclaredCNF q k sem)
      (encDeclaredCSP encRel) encDeclaredCNF := by
  have hpair : ComputableInPolyTime (fun x : DeclaredCSP Rel => (x.numVars, x.formula))
      (encDeclaredCSP encRel) (encProd encUnary (encCSP encRel encNat)) := by
    polytime
  have hformula : ComputableInPolyTime
      (fun x : DeclaredCSP Rel => toOneHotCNFBounded q k x.numVars x.formula sem)
      (encDeclaredCSP encRel) encCNF :=
    (computableInPolyTime_toOneHotCNFBounded_of_forall encRel q k sem hsem).comp hpair
  polytime [toOneHotDeclaredCNF]

/-- Over a finite relation alphabet `Rel`, `toOneHotDeclaredCNF q k sem` is polynomial-time. -/
theorem computableInPolyTime_toOneHotDeclaredCNF_of_finite [Finite Rel]
    (encRel : Rel ↪ List Bool) (q k : ℕ) (sem : Rel → List (Fin q) → Bool) :
    ComputableInPolyTime (toOneHotDeclaredCNF q k sem)
      (encDeclaredCSP encRel) encDeclaredCNF :=
  computableInPolyTime_toOneHotDeclaredCNF_of_forall encRel q k sem fun _ _ => of_finite _

end CSP

/-! ### General conditional counting runtime transfers -/

namespace CountingTransfer

open ComputableInPolyTime

@[fun_prop]
theorem computableInPolyTime_padDeclaredVars :
    ComputableInPolyTime (fun p : DeclaredCNF => CNF.padDeclaredVars p.numVars p.formula)
      encDeclaredCNF encCNF := by
  polytime [CNF.padDeclaredVars]

/-- Convert any plain `(max k 2)`-CNF model counter on `encCNF` running in time
`2 ^ E φ.numVars * (|φ| + 1) ^ e₀` and polynomial space into a declared `k`-CNF counter on
`encDeclaredCNF` running in time `2 ^ E p.numVars * (|p| + 1) ^ e` and polynomial space. -/
theorem declaredCounter_of_modelCounter {k : ℕ} {countCNF : CNF ℕ → ℕ} {T₀ S₀ : CNF ℕ → ℕ}
    {E : ℕ → ℕ} {e₀ b₀ : ℕ}
    (hcount : ComputableInOWithOutput countCNF encCNF encNat T₀ S₀)
    (hspec : ∀ φ : CNF ℕ, (∀ cl ∈ φ, cl.length ≤ max k 2) → countCNF φ = φ.modelCount)
    (hT₀ : ∀ φ, T₀ φ ≤ 2 ^ E φ.numVars * ((encCNF φ).length + 1) ^ e₀)
    (hS₀ : ∀ φ, S₀ φ ≤ ((encCNF φ).length + 1) ^ b₀) :
    ∃ (countDecl : DeclaredCNF → ℕ) (e b : ℕ),
      (∀ p : DeclaredCNF, CNF.validDeclaredInput k p.numVars p.formula = true →
        countDecl p = p.formula.modelCountOn (Finset.range p.numVars)) ∧
      ComputableInOWithOutput countDecl encDeclaredCNF encNat
        (fun p => 2 ^ E p.numVars * ((encDeclaredCNF p).length + 1) ^ e)
        (fun p => ((encDeclaredCNF p).length + 1) ^ b) := by
  have : ComputableInPolyTime
      (fun p : DeclaredCNF => CNF.validDeclaredInput k p.numVars p.formula)
      encDeclaredCNF encBool :=
    (CNF.computableInPolyTime_validDeclaredInput k id').comp
      (show ComputableInPolyTime (fun p : DeclaredCNF => (p.numVars, p.formula))
        encDeclaredCNF (encProd encUnary encCNF) by fun_prop)
  set pad : DeclaredCNF → CNF ℕ := fun p =>
    if CNF.validDeclaredInput k p.numVars p.formula then CNF.padDeclaredVars p.numVars p.formula
    else CNF.padDeclaredVars p.numVars [[]]
  have hpad : ComputableInPolyTime pad encDeclaredCNF encCNF := by
    polytime [pad, CNF.padDeclaredVars]
  have hnum (p : DeclaredCNF) : (pad p).numVars = p.numVars := by
    dsimp only [pad]
    split_ifs with hp
    · exact CNF.numVars_padDeclaredVars (CNF.validDeclaredInput_eq_true_iff.mp hp).2
    · exact CNF.numVars_padDeclaredVars (by simp [CNF.vars])
  obtain ⟨e, b, hcomp⟩ := hcount.comp_polyTime hpad
    (E := fun p => E p.numVars)
    (fun p => by simpa only [hnum p] using hT₀ (pad p))
    (fun p => hS₀ (pad p))
  refine ⟨fun p => countCNF (pad p), e, b, fun p hp => ?_, hcomp⟩
  obtain ⟨hw, hsub⟩ := CNF.validDeclaredInput_eq_true_iff.mp hp
  simp only [pad, hp, ↓reduceIte]
  rw [hspec _ (fun _ hc => CNF.length_clause_padDeclaredVars_le hw hc),
    CNF.modelCount_padDeclaredVars hsub]

/-- **General conditional counting runtime transfer:** any declared `k`-CNF counter running in time
`2 ^ E N * (|p| + 1) ^ e₀` and polynomial space with monotone `E` transfers across any
polynomial-time compilation `g : α → DeclaredCNF` and guard `valid : α → Bool` satisfying
`(g x).numVars ≤ C * μ x + D` under `valid x = true`. -/
theorem transfer_declaredCounter {α : Type} {encA : α ↪ List Bool} (k : ℕ)
    {countDecl : DeclaredCNF → ℕ} {T₀ S₀ : DeclaredCNF → ℕ} {E : ℕ → ℕ} (hE : Monotone E)
    {e₀ b₀ : ℕ}
    (hcount : ComputableInOWithOutput countDecl encDeclaredCNF encNat T₀ S₀)
    (hspec : ∀ p : DeclaredCNF, CNF.validDeclaredInput k p.numVars p.formula = true →
      countDecl p = p.formula.modelCountOn (Finset.range p.numVars))
    (hT₀ : ∀ p, T₀ p ≤ 2 ^ E p.numVars * ((encDeclaredCNF p).length + 1) ^ e₀)
    (hS₀ : ∀ p, S₀ p ≤ ((encDeclaredCNF p).length + 1) ^ b₀)
    {g : α → DeclaredCNF} (hg : ComputableInPolyTime g encA encDeclaredCNF)
    {valid : α → Bool} (hvalid : ComputableInPolyTime valid encA encBool)
    (μ : α → ℕ) (C D : ℕ)
    (hvalid_imp : ∀ x, valid x = true →
      CNF.validDeclaredInput k (g x).numVars (g x).formula = true ∧
        (g x).numVars ≤ C * μ x + D) :
    ∃ (count : α → ℕ) (e b : ℕ),
      (∀ x, count x =
        if valid x then (g x).formula.modelCountOn (Finset.range (g x).numVars) else 0) ∧
      ComputableInOWithOutput count encA encNat
        (fun x => 2 ^ E (C * μ x + D) * ((encA x).length + 1) ^ e)
        (fun x => ((encA x).length + 1) ^ b) := by
  set g' : α → DeclaredCNF := fun x => if valid x then g x else ⟨0, [[]]⟩
  have hg' : ComputableInPolyTime g' encA encDeclaredCNF :=
    hvalid.ite hg (const (⟨0, [[]]⟩ : DeclaredCNF))
  have hle (x : α) : (g' x).numVars ≤ C * μ x + D := by
    dsimp only [g']
    split_ifs with hx
    · exact (hvalid_imp x hx).2
    · exact Nat.zero_le _
  obtain ⟨e, b, hcomp⟩ := hcount.comp_polyTime hg'
    (E := fun x => E (C * μ x + D))
    (fun x => (hT₀ (g' x)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (hE (hle x)))))
    (fun x => hS₀ (g' x))
  refine ⟨fun x => countDecl (g' x), e, b, fun x => ?_, hcomp⟩
  dsimp only [g']
  split_ifs with hx
  · exact hspec (g x) (hvalid_imp x hx).1
  · have hv0 : CNF.validDeclaredInput k 0 ([[]] : CNF ℕ) = true := by
      rw [CNF.validDeclaredInput_eq_true_iff]
      simp [CNF.vars]
    rw [hspec ⟨0, [[]]⟩ hv0]
    simp only [CNF.modelCountOn, CNF.eval, Clause.eval, List.all_cons, List.any_nil,
      Bool.false_and, Bool.false_eq_true, Finset.filter_false, Finset.card_empty]

/-! ### Conditional runtime transfers for the six CNF counting encodings -/

/-- **Row 1 conditional transfer (`#IndependentSet`, width `2`, `n = |V|`)**: any declared `2`-CNF
counter with monotone exponent `E` yields an independent-set counter in time
`2 ^ E G.vertices.toFinset.card * (|G| + 1) ^ e` and polynomial space. -/
theorem exists_indepSetCounter_of_declaredCounter
    {countDecl : DeclaredCNF → ℕ} {T₀ S₀ : DeclaredCNF → ℕ} {E : ℕ → ℕ} (hE : Monotone E)
    {e₀ b₀ : ℕ}
    (hcount : ComputableInOWithOutput countDecl encDeclaredCNF encNat T₀ S₀)
    (hspec : ∀ p : DeclaredCNF, CNF.validDeclaredInput 2 p.numVars p.formula = true →
      countDecl p = p.formula.modelCountOn (Finset.range p.numVars))
    (hT₀ : ∀ p, T₀ p ≤ 2 ^ E p.numVars * ((encDeclaredCNF p).length + 1) ^ e₀)
    (hS₀ : ∀ p, S₀ p ≤ ((encDeclaredCNF p).length + 1) ^ b₀) :
    ∃ (count : Graph → ℕ) (e b : ℕ),
      (∀ G : Graph, count G =
        Nat.card {S : Finset {v : ℕ // v ∈ G.vertices} //
          G.induced.IsIndepSet (S : Set {v : ℕ // v ∈ G.vertices})}) ∧
      ComputableInOWithOutput count encGraph encNat
        (fun G => 2 ^ E G.vertices.toFinset.card * ((encGraph G).length + 1) ^ e)
        (fun G => ((encGraph G).length + 1) ^ b) := by
  have hg : ComputableInPolyTime
      (fun G : Graph =>
        (⟨G.toIndepSetCNF.denseRelabel.numVars, G.toIndepSetCNF.denseRelabel⟩ : DeclaredCNF))
      encGraph encDeclaredCNF := by
    have := Graph.computableInPolyTime_toIndepSetCNF
    fun_prop
  obtain ⟨count, e, b, hcspec, hcinO⟩ :=
    transfer_declaredCounter 2 hE hcount hspec hT₀ hS₀ hg (const true)
      (fun G => G.vertices.toFinset.card) 1 0 fun G _ => by
        have hw : ∀ cl ∈ G.toIndepSetCNF.denseRelabel, cl.length ≤ 2 :=
          (CNF.all_length_le_denseRelabel G.toIndepSetCNF).mpr fun _ hc =>
            (Graph.length_clause_toIndepSetCNF hc).le
        refine ⟨CNF.validDeclaredInput_eq_true_iff.mpr
          ⟨hw, by rw [CNF.vars_denseRelabel_toFinset, CNF.numVars_denseRelabel]⟩, ?_⟩
        simp [CNF.numVars_denseRelabel, Graph.numVars_toIndepSetCNF]
  refine ⟨count, e, b, fun G => ?_, ?_⟩
  · simp only [hcspec G, ↓reduceIte, CNF.numVars_denseRelabel, CNF.modelCountOn_denseRelabel,
      Graph.modelCount_toIndepSetCNF]
  · simpa only [Nat.one_mul, Nat.add_zero] using hcinO

/-- **Row 2 conditional transfer (`#q-Coloring`, width `max q 2`, `n = q * |V|`)**: any declared
`(max q 2)`-CNF counter with monotone exponent `E` yields a proper `q`-colouring counter in time
`2 ^ E (q * G.vertices.toFinset.card) * (|G| + 1) ^ e` and polynomial space. -/
theorem exists_coloringCounter_of_declaredCounter (q : ℕ)
    {countDecl : DeclaredCNF → ℕ} {T₀ S₀ : DeclaredCNF → ℕ} {E : ℕ → ℕ} (hE : Monotone E)
    {e₀ b₀ : ℕ}
    (hcount : ComputableInOWithOutput countDecl encDeclaredCNF encNat T₀ S₀)
    (hspec : ∀ p : DeclaredCNF, CNF.validDeclaredInput (max q 2) p.numVars p.formula = true →
      countDecl p = p.formula.modelCountOn (Finset.range p.numVars))
    (hT₀ : ∀ p, T₀ p ≤ 2 ^ E p.numVars * ((encDeclaredCNF p).length + 1) ^ e₀)
    (hS₀ : ∀ p, S₀ p ≤ ((encDeclaredCNF p).length + 1) ^ b₀) :
    ∃ (count : Graph → ℕ) (e b : ℕ),
      (∀ G : Graph, count G = Nat.card (G.induced.Coloring (Fin q))) ∧
      ComputableInOWithOutput count encGraph encNat
        (fun G => 2 ^ E (q * G.vertices.toFinset.card) * ((encGraph G).length + 1) ^ e)
        (fun G => ((encGraph G).length + 1) ^ b) := by
  have hg : ComputableInPolyTime
      (fun G : Graph => (⟨q * G.distinctVertices.length, G.toColoringCNF q⟩ : DeclaredCNF))
      encGraph encDeclaredCNF := by
    have := Graph.computableInPolyTime_distinctVertices
    have := Graph.computableInPolyTime_toColoringCNF q
    polytime
  obtain ⟨count, e, b, hcspec, hcinO⟩ :=
    transfer_declaredCounter (max q 2) hE hcount hspec hT₀ hS₀ hg (const true)
      (fun G => G.vertices.toFinset.card) q 0 fun G _ =>
        ⟨Graph.validDeclaredInput_toColoringCNF q G,
          by simp [Graph.length_distinctVertices]⟩
  refine ⟨count, e, b, fun G => ?_, ?_⟩
  · simp only [hcspec G, ↓reduceIte, Graph.modelCountOn_toColoringCNF]
  · simpa only [Nat.add_zero] using hcinO

/-- Declared wire count `|E| + gates` of `Graph.toPerfectMatchingCNF` is polynomial-time in
unary. -/
theorem computableInPolyTime_perfectMatchingDeclaredVars :
    ComputableInPolyTime
      (fun G : Graph => G.edgeList.length + G.perfectMatchingCircuit.gates.length)
      encGraph encUnary := by
  have := Graph.computableInPolyTime_edgeList
  have : ComputableInPolyTime Graph.perfectMatchingWires
      encGraph (encList (encList encUnary)) := by
    unfold Graph.perfectMatchingWires Graph.incident
    fun_prop
  refine (show ComputableInPolyTime
      (fun G : Graph => G.edgeList.length +
        (1 + (3 * G.perfectMatchingWires.flatten.length + 4 * G.perfectMatchingWires.length)))
      encGraph encUnary by fun_prop).of_enc_eq fun G => congrArg encUnary ?_
  rw [Graph.perfectMatchingCircuit, Circuits.Boolean.length_seqExactlyOneAll, List.length_flatten]
  omega

/-- **Row 3 conditional transfer (`#PerfectMatching`, width `3`, `n ≤ 7 * (|V| + |E|) + 1`)**:
any declared `3`-CNF counter with monotone exponent `E` yields an exact perfect-matching counter on
general graphs in time `2 ^ E (7 * (|V| + |E|) + 1) * (|G| + 1) ^ e` and polynomial space. -/
theorem exists_perfectMatchingCounter_of_declaredCounter
    {countDecl : DeclaredCNF → ℕ} {T₀ S₀ : DeclaredCNF → ℕ} {E : ℕ → ℕ} (hE : Monotone E)
    {e₀ b₀ : ℕ}
    (hcount : ComputableInOWithOutput countDecl encDeclaredCNF encNat T₀ S₀)
    (hspec : ∀ p : DeclaredCNF, CNF.validDeclaredInput 3 p.numVars p.formula = true →
      countDecl p = p.formula.modelCountOn (Finset.range p.numVars))
    (hT₀ : ∀ p, T₀ p ≤ 2 ^ E p.numVars * ((encDeclaredCNF p).length + 1) ^ e₀)
    (hS₀ : ∀ p, S₀ p ≤ ((encDeclaredCNF p).length + 1) ^ b₀) :
    ∃ (count : Graph → ℕ) (e b : ℕ),
      (∀ G : Graph, count G = Nat.card {M : G.induced.Subgraph // M.IsPerfectMatching}) ∧
      ComputableInOWithOutput count encGraph encNat
        (fun G => 2 ^ E (7 * (G.vertices.toFinset.card + G.edgeList.length) + 1) *
          ((encGraph G).length + 1) ^ e)
        (fun G => ((encGraph G).length + 1) ^ b) := by
  have hg : ComputableInPolyTime
      (fun G : Graph =>
        (⟨G.edgeList.length + G.perfectMatchingCircuit.gates.length,
          G.toPerfectMatchingCNF⟩ : DeclaredCNF))
      encGraph encDeclaredCNF :=
    encDeclaredCNF_mk_polyTime computableInPolyTime_perfectMatchingDeclaredVars
      Graph.computableInPolyTime_toPerfectMatchingCNF
  obtain ⟨count, e, b, hcspec, hcinO⟩ :=
    transfer_declaredCounter 3 hE hcount hspec hT₀ hS₀ hg (const true)
      (fun G => G.vertices.toFinset.card + G.edgeList.length) 7 1 fun G _ => by
        refine ⟨Graph.validDeclaredInput_toPerfectMatchingCNF G, ?_⟩
        dsimp only
        have h := Graph.length_perfectMatchingCircuit_le G
        omega
  refine ⟨count, e, b, fun G => ?_, hcinO⟩
  simp only [hcspec G, ↓reduceIte, Graph.modelCountOn_toPerfectMatchingCNF]

/-- **Row 4 conditional transfer (one-hot `#CSP` over `Fin q`, width `max q (max k 2)`,
`n = q * N`)**: any declared `(max q (max k 2))`-CNF counter with monotone exponent `E` transfers
to finite-domain `#CSP` in time `2 ^ E (q * N) * (|x| + 1) ^ e` and polynomial space. -/
theorem exists_oneHotCSPCounter_of_declaredCounter {Rel : Type} (encRel : Rel ↪ List Bool)
    {q : ℕ} (hq : 0 < q) (k : ℕ) (sem : Rel → List (Fin q) → Bool)
    (hsem : ∀ ts : List (Fin q), ts.length ≤ k →
      ComputableInPolyTime (fun R : Rel => sem R ts) encRel encBool)
    {countDecl : DeclaredCNF → ℕ} {T₀ S₀ : DeclaredCNF → ℕ} {E : ℕ → ℕ} (hE : Monotone E)
    {e₀ b₀ : ℕ}
    (hcount : ComputableInOWithOutput countDecl encDeclaredCNF encNat T₀ S₀)
    (hspec : ∀ p : DeclaredCNF,
      CNF.validDeclaredInput (max q (max k 2)) p.numVars p.formula = true →
      countDecl p = p.formula.modelCountOn (Finset.range p.numVars))
    (hT₀ : ∀ p, T₀ p ≤ 2 ^ E p.numVars * ((encDeclaredCNF p).length + 1) ^ e₀)
    (hS₀ : ∀ p, S₀ p ≤ ((encDeclaredCNF p).length + 1) ^ b₀) :
    letI : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
    ∃ (count : DeclaredCSP Rel → ℕ) (e b : ℕ),
      (∀ x, count x = if CSP.validDeclaredCSP k x.numVars x.formula then
        x.formula.modelCountOn sem (Finset.range x.numVars) else 0) ∧
      ComputableInOWithOutput count (encDeclaredCSP encRel) encNat
        (fun x => 2 ^ E (q * x.numVars) * ((encDeclaredCSP encRel x).length + 1) ^ e)
        (fun x => ((encDeclaredCSP encRel x).length + 1) ^ b) := by
  let : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨count, e, b, hcspec, hcinO⟩ :=
    transfer_declaredCounter (max q (max k 2)) hE hcount hspec hT₀ hS₀
      (CSP.computableInPolyTime_toOneHotDeclaredCNF_of_forall encRel q k sem hsem)
      (CSP.computableInPolyTime_validDeclaredCSP encRel k)
      DeclaredCSP.numVars q 0 fun x hx =>
        ⟨Cslib.Logic.PL.CSP.validDeclaredInput_toOneHotCNFBounded sem hx,
          by simp [CSP.toOneHotDeclaredCNF, Nat.mul_comm]⟩
  refine ⟨count, e, b, fun x => ?_, ?_⟩
  · rw [hcspec x]
    split_ifs with hx
    · exact CSP.modelCountOn_toOneHotDeclaredCNF hq sem hx
    · rfl
  · simpa only [Nat.add_zero] using hcinO

/-- **Row 5 conditional transfer (`#k-SetSplitting`, width `k`, `n = |U|`)**: any declared `k`-CNF
counter with monotone exponent `E` counts ordered splitting bipartitions on valid instances of set
size `≤ k` in time `2 ^ E x.ground.toFinset.card * (|x| + 1) ^ e` and polynomial space. -/
theorem exists_setSplittingCounter_of_declaredCounter (k : ℕ)
    {countDecl : DeclaredCNF → ℕ} {T₀ S₀ : DeclaredCNF → ℕ} {E : ℕ → ℕ} (hE : Monotone E)
    {e₀ b₀ : ℕ}
    (hcount : ComputableInOWithOutput countDecl encDeclaredCNF encNat T₀ S₀)
    (hspec : ∀ p : DeclaredCNF, CNF.validDeclaredInput k p.numVars p.formula = true →
      countDecl p = p.formula.modelCountOn (Finset.range p.numVars))
    (hT₀ : ∀ p, T₀ p ≤ 2 ^ E p.numVars * ((encDeclaredCNF p).length + 1) ^ e₀)
    (hS₀ : ∀ p, S₀ p ≤ ((encDeclaredCNF p).length + 1) ^ b₀) :
    ∃ (count : SetSplittingInstance → ℕ) (e b : ℕ),
      (∀ x : SetSplittingInstance,
        count x = if x.maxSetSizeBool k then x.count else 0) ∧
      ComputableInOWithOutput count encSetSplitting encNat
        (fun x => 2 ^ E x.ground.toFinset.card * ((encSetSplitting x).length + 1) ^ e)
        (fun x => ((encSetSplitting x).length + 1) ^ b) := by
  obtain ⟨count, e, b, hcspec, hcinO⟩ :=
    transfer_declaredCounter k hE hcount hspec hT₀ hS₀
      SetSplittingInstance.computableInPolyTime_toDeclaredCNF
      (SetSplittingInstance.computableInPolyTime_maxSetSizeBool k)
      (fun x => x.ground.toFinset.card) 1 0 fun x hx =>
        ⟨SetSplittingInstance.validDeclaredInput_toDeclaredCNF hx,
          by simp [SetSplittingInstance.toDeclaredCNF,
            SetSplittingInstance.length_distinctGround]⟩
  refine ⟨count, e, b, fun x => ?_, ?_⟩
  · rw [hcspec x]
    split_ifs with hx
    · exact SetSplittingInstance.modelCountOn_toDeclaredCNF
        ((SetSplittingInstance.maxSetSizeBool_eq_true_iff k x).mp hx).1
    · rfl
  · simpa only [Nat.one_mul, Nat.add_zero] using hcinO

/-- **Row 6 conditional transfer (constant-locality Boolean map preimage counting, width `k`,
`n = G.numVars`)**: any declared `k`-CNF counter with monotone exponent `E` counts preimages of
`k`-local Boolean maps in time `2 ^ E q.1.numVars * (|q| + 1) ^ e` and polynomial space. -/
theorem exists_localMapPreimageCounter_of_declaredCounter (k : ℕ)
    {countDecl : DeclaredCNF → ℕ} {T₀ S₀ : DeclaredCNF → ℕ} {E : ℕ → ℕ} (hE : Monotone E)
    {e₀ b₀ : ℕ}
    (hcount : ComputableInOWithOutput countDecl encDeclaredCNF encNat T₀ S₀)
    (hspec : ∀ p : DeclaredCNF, CNF.validDeclaredInput k p.numVars p.formula = true →
      countDecl p = p.formula.modelCountOn (Finset.range p.numVars))
    (hT₀ : ∀ p, T₀ p ≤ 2 ^ E p.numVars * ((encDeclaredCNF p).length + 1) ^ e₀)
    (hS₀ : ∀ p, S₀ p ≤ ((encDeclaredCNF p).length + 1) ^ b₀) :
    ∃ (count : LocalMap × List Bool → ℕ) (e b : ℕ),
      (∀ q : LocalMap × List Bool,
        count q = if q.1.Valid k then q.1.preimageCount q.2 else 0) ∧
      ComputableInOWithOutput count encLocalMapQuery encNat
        (fun q => 2 ^ E q.1.numVars * ((encLocalMapQuery q).length + 1) ^ e)
        (fun q => ((encLocalMapQuery q).length + 1) ^ b) := by
  have hv : ComputableInPolyTime (fun q : LocalMap × List Bool => q.1.Valid k)
      encLocalMapQuery encBool :=
    (computableInPolyTime_localMap_valid k).comp (fst encLocalMap encBits)
  obtain ⟨count, e, b, hcspec, hcinO⟩ :=
    transfer_declaredCounter k hE hcount hspec hT₀ hS₀
      (LocalMap.computableInPolyTime_toDeclaredCNF k) hv
      (fun q => q.1.numVars) 1 0 fun q _ =>
        ⟨LocalMap.validDeclaredInput_toDeclaredCNF (le_refl k) q, by simp⟩
  refine ⟨count, e, b, fun q => ?_, ?_⟩
  · rw [hcspec q]
    split_ifs with hq
    · simp only [LocalMap.modelCountOn_toDeclaredCNF, hq, ↓reduceIte]
    · rfl
  · simpa only [Nat.one_mul, Nat.add_zero] using hcinO

end CountingTransfer

end Cslib.Complexity
