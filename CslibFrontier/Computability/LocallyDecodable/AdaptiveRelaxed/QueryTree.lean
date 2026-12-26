/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.FreeM.QueryTree
public import CslibFrontier.Computability.DecisionTree.QueryTree
public import CslibFrontier.Computability.LocallyDecodable.Basic
public import CslibFrontier.Init

import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Probability.PMF.Expect

/-!
# Bounded-depth adaptive query-tree compilation for relaxed local decoders

This module defines adaptive `(q, δ, ε_c, s)` relaxed local decoders over `ProbOracleComp`
(`RelaxedLocalDecoder`, `IsAdaptiveRelaxedTargetDecoder`, `IsAdaptiveRelaxedLDC`) allowing `⊥`
(`none`) aborts and repeated queries, and compiles every `q`-query-bounded probabilistic decoder
over a finite query alphabet `B` into a finitely supported distribution over `Cslib.QueryTree`
(`toQueryTreePMF`) via `ProbOracleComp.coinLaw` and `ProbOracleComp.fixCoins` (`CoinFixing`) and
`Cslib.QueryTree.ofOracleComp`, preserving `decodeTraceLaw` (`map_queryList_eval_toQueryTreePMF`)
and `decodeLaw` (`map_eval_toQueryTreePMF`).

## Modeling conventions

* `Cslib.QueryTree P B α q` models deterministic adaptive query trees of depth at most `q`, where
  leaves `.ret out` permit early termination and `.query pos next` branches on the queried symbol
  `B` (repeated queries to `pos` along a branch are allowed).
* `IsAdaptiveRelaxedLDC` and `IsAdaptiveTreeLDC` adopt the **two-condition** relaxed local decoding
  formulation: completeness error at most `ε_c` (`≥ 1 - ε_c` outputting `some (x i)`) on
  uncorrupted codewords and relaxed soundness error at most `s` (`≤ s` outputting a non-abort
  symbol `some v` with `v ≠ x i`) on every word within Hamming radius `δ |P|`, omitting any
  separate average non-abort (`≠ ⊥`) rate condition. Lower bounds proved from `IsAdaptiveRelaxedLDC`
  or `IsAdaptiveTreeLDC` therefore apply strictly more generally than under the three-condition
  definition.

## Main definitions

* `Cslib.Code.RelaxedLocalDecoder`, `Cslib.Code.IsAdaptiveRelaxedTargetDecoder`,
  `Cslib.Code.IsAdaptiveRelaxedLDC`, `Cslib.Code.IsAdaptiveTreeTargetDecoder`,
  `Cslib.Code.IsAdaptiveTreeLDC`.
* `Cslib.Code.toQueryTreePMF`: finitely supported query-tree distribution obtained via
  `ProbOracleComp.coinLaw`, `ProbOracleComp.fixCoins`, and `Cslib.QueryTree.ofOracleComp`.

## Main results

* `Cslib.Code.toQueryTreePMF_interpret_query`: compiling a coin-free oracle program recovers its
  deterministic query tree `Cslib.QueryTree.ofOracleComp` as a point mass.
* `Cslib.Code.map_eval_toQueryTreePMF`:
  `(toQueryTreePMF q prog hq).map (·.eval y) = decodeLaw prog y`.
* `Cslib.Code.map_queryList_eval_toQueryTreePMF`:
  `(toQueryTreePMF q prog hq).map (fun t => (t.queryList y, t.eval y)) = decodeTraceLaw prog y`.
* `Cslib.Code.expectedReads_eq_tsum_toQueryTreePMF`:
  `expectedReads prog y j = ∑' t, toQueryTreePMF q prog hq t * ((t.queryList y).count j : ℝ≥0∞)`.
* `Cslib.Code.IsAdaptiveRelaxedTargetDecoder.toTreeTargetDecoder`,
  `Cslib.Code.IsAdaptiveRelaxedLDC.toAdaptiveTreeLDC`: embedding `ProbOracleComp` relaxed decoders
  into bounded-depth adaptive query-tree distributions.
-/

namespace Cslib.Code

open Finset OracleComp
open Cslib.Probability.PMF
open scoped ENNReal

public section

/-! ### Adaptive relaxed decoders and tree compilation -/

section Decoders

variable {ι P B A : Type}

/-- An adaptive relaxed local decoder: for each message index `i`, a probabilistic oracle program
querying codeword coordinates `P → B` and outputting `Option A` (`none` = abort `⊥`). -/
abbrev RelaxedLocalDecoder (ι P B A : Type) :=
  ι → ProbOracleComp (fun _ : P => B) (Option A)

/-- Adaptive `(q, δ, ε_c, s)` relaxed target decoder over `ProbOracleComp`. -/
structure IsAdaptiveRelaxedTargetDecoder [Fintype P] [DecidableEq B] [DecidableEq A]
    {X : Type} (C : X → P → B) (target : X → ι → A) (q : ℕ) (δ ε_c s : ℝ)
    (D : RelaxedLocalDecoder ι P B A) : Prop where
  /-- Every target decoder makes at most `q` queries on every execution path. -/
  isQueryBounded : ∀ i, (D i).IsQueryBounded q
  /-- Completeness `≥ 1 - ε_c` on every uncorrupted codeword. -/
  completeness : ∀ x i, 1 - ε_c ≤ (decodeLaw (D i) (C x) (some (target x i))).toReal
  /-- Relaxed soundness `≤ s` against outputting a wrong non-abort symbol. -/
  soundness : ∀ x i (w : P → B), (hammingDist w (C x) : ℝ) ≤ δ * Fintype.card P →
    ((decodeLaw (D i) w).toOuterMeasure
      {o : Option A | o ≠ some (target x i) ∧ o ≠ none}).toReal ≤ s

/-- Existence of an adaptive `(q, δ, ε_c, s)` relaxed local decoder for `C`. -/
@[expose] def IsAdaptiveRelaxedLDC [Fintype P] [DecidableEq B] [DecidableEq A]
    (C : (ι → A) → P → B) (q : ℕ) (δ ε_c s : ℝ) : Prop :=
  ∃ D : RelaxedLocalDecoder ι P B A,
    IsAdaptiveRelaxedTargetDecoder C (fun x i => x i) q δ ε_c s D

/-- Tree-distribution form of an adaptive `(q, δ, ε_c, s)` relaxed target decoder. -/
structure IsAdaptiveTreeTargetDecoder [Fintype P] [DecidableEq B] [DecidableEq A]
    {X : Type} (C : X → P → B) (target : X → ι → A) {q : ℕ} (δ ε_c s : ℝ)
    (μ : ι → PMF (QueryTree P B (Option A) q)) : Prop where
  /-- Completeness `≥ 1 - ε_c` on every uncorrupted codeword. -/
  completeness : ∀ x i,
    1 - ε_c ≤ (((μ i).map (·.eval (C x))) (some (target x i))).toReal
  /-- Relaxed soundness `≤ s` against outputting a wrong non-abort symbol. -/
  soundness : ∀ x i (w : P → B), (hammingDist w (C x) : ℝ) ≤ δ * Fintype.card P →
    (((μ i).map (·.eval w)).toOuterMeasure
      {o : Option A | o ≠ some (target x i) ∧ o ≠ none}).toReal ≤ s

/-- Existence of a `q`-bounded adaptive query-tree `(δ, ε_c, s)` relaxed local decoder for `C`. -/
@[expose] def IsAdaptiveTreeLDC [Fintype P] [DecidableEq B] [DecidableEq A]
    (C : (ι → A) → P → B) (q : ℕ) (δ ε_c s : ℝ) : Prop :=
  ∃ μ : ι → PMF (QueryTree P B (Option A) q),
    IsAdaptiveTreeTargetDecoder C (fun x i => x i) δ ε_c s μ

/-- Presample all internal coins of a `q`-query-bounded `ProbOracleComp` via
`ProbOracleComp.coinLaw` and `ProbOracleComp.fixCoins`, converting each resulting deterministic
program with `Cslib.QueryTree.ofOracleComp` into a finitely supported distribution over
`QueryTree P B α q`. -/
noncomputable def toQueryTreePMF {P B α : Type} [Fintype B]
    (q : ℕ) (prog : ProbOracleComp (fun _ : P => B) α) (hq : prog.IsQueryBounded q) :
    PMF (QueryTree P B α q) :=
  (ProbOracleComp.coinLaw prog).map fun ω =>
    QueryTree.ofOracleComp (ProbOracleComp.fixCoins prog ω)
      (ProbOracleComp.isQueryBounded_fixCoins hq ω)

/-- Evaluating both the ordered query trace and output of the compiled query-tree distribution
on `y` reproduces `decodeTraceLaw prog y`. -/
theorem map_queryList_eval_toQueryTreePMF {P B α : Type} [Fintype B]
    (q : ℕ) (prog : ProbOracleComp (fun _ : P => B) α) (hq : prog.IsQueryBounded q)
    (y : P → B) :
    (toQueryTreePMF q prog hq).map (fun t => (t.queryList y, t.eval y)) =
      decodeTraceLaw prog y := by
  let oracle : P → StateT (List P) PMF B := fun j acc => PMF.pure (y j, acc ++ [j])
  have hdet (n : ℕ) (p : OracleComp (fun _ : P => B) α) (hp : p.IsQueryBounded n) (acc : List P) :
      OracleComp.runWith oracle p acc =
        PMF.pure ((QueryTree.ofOracleComp p hp).eval y,
          acc ++ (QueryTree.ofOracleComp p hp).queryList y) := by
    induction p generalizing n acc with
    | pure a =>
      simp only [QueryTree.ofOracleComp, QueryTree.eval_ret, QueryTree.queryList_ret,
        List.append_nil]
      rfl
    | liftBind j cont ih =>
      cases n with
      | zero => exact False.elim (Nat.not_succ_le_zero 0 (IsCostBounded.liftBind_iff.mp hp).1)
      | succ n =>
        simpa only [OracleComp.runWith, PFunctor.FreeM.foldFreeM, oracle, PMF.pure_bind,
          List.append_assoc, List.singleton_append, QueryTree.ofOracleComp, QueryTree.eval_query,
          QueryTree.queryList_query] using
          ih (y j) n ((IsCostBounded.liftBind_iff.mp hp).2 (y j)) (acc ++ [j])
  have hprob (r : ProbOracleComp (fun _ : P => B) α) (acc : List P) :
      ProbOracleComp.runWith oracle r acc =
        (decodeTraceLaw r y).map fun p => (p.2, acc ++ p.1) := by
    induction r generalizing acc with
    | pure a =>
      simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
        decodeTraceLaw, PMF.pure_map, List.append_nil]
    | liftBind q' cont ih =>
      cases q' with
      | inl n =>
        simp only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
          OracleComp.sumHandler, PMF.bind_map, decodeTraceLaw, PMF.map_bind]
        exact congrArg _ (funext fun c => ih c acc)
      | inr j =>
        simpa only [ProbOracleComp.runWith, OracleComp.runWith, PFunctor.FreeM.foldFreeM,
          OracleComp.sumHandler, oracle, PMF.pure_bind, decodeTraceLaw, PMF.map_comp,
          Function.comp_def, List.append_assoc, List.singleton_append] using
          ih (y j) (acc ++ [j])
  have hrun := congrArg (PMF.map Prod.swap)
    (ProbOracleComp.coinLaw_bind_runWith_fixCoins oracle prog [])
  have hid : (decodeTraceLaw prog y).map (fun x => x) = decodeTraceLaw prog y := PMF.map_id _
  rw [toQueryTreePMF, PMF.map_comp, PMF.map]
  simpa only [hdet q _ (ProbOracleComp.isQueryBounded_fixCoins hq _), hprob, List.nil_append,
    PMF.map_bind, PMF.pure_map, PMF.map_comp, Prod.swap_prod_mk, Function.comp_def,
    Prod.mk.eta, hid] using hrun

/-- Evaluating the compiled query-tree distribution on `y` reproduces `decodeLaw prog y`. -/
theorem map_eval_toQueryTreePMF {P B α : Type} [Fintype B] (q : ℕ)
    (prog : ProbOracleComp (fun _ : P => B) α) (hq : prog.IsQueryBounded q) (y : P → B) :
    (toQueryTreePMF q prog hq).map (·.eval y) = decodeLaw prog y := by
  rw [← map_snd_decodeTraceLaw, ← map_queryList_eval_toQueryTreePMF q prog hq y, PMF.map_comp]
  rfl

/-- The expected number of reads of position `j` against `y` equals the `toQueryTreePMF`-average
of the query multiplicity `(t.queryList y).count j`. -/
theorem expectedReads_eq_tsum_toQueryTreePMF {P B α : Type} [DecidableEq P]
    [Fintype B] (q : ℕ) (prog : ProbOracleComp (fun _ : P => B) α)
    (hq : prog.IsQueryBounded q) (y : P → B) (j : P) :
    expectedReads prog y j =
      ∑' t, toQueryTreePMF q prog hq t * ((t.queryList y).count j : ℝ≥0∞) := by
  rw [expectedReads_eq_tsum_decodeTraceLaw, ← map_queryList_eval_toQueryTreePMF q prog hq y,
    tsum_map_mul]

/-- Any `IsAdaptiveRelaxedTargetDecoder` induces an `IsAdaptiveTreeTargetDecoder`. -/
theorem IsAdaptiveRelaxedTargetDecoder.toTreeTargetDecoder [Fintype P] [Fintype B]
    [DecidableEq B] [DecidableEq A] {X : Type} {C : X → P → B} {target : X → ι → A}
    {q : ℕ} {δ ε_c s : ℝ} {D : RelaxedLocalDecoder ι P B A}
    (hD : IsAdaptiveRelaxedTargetDecoder C target q δ ε_c s D) :
    IsAdaptiveTreeTargetDecoder C target δ ε_c s
      (fun i => toQueryTreePMF q (D i) (hD.isQueryBounded i)) where
  completeness x i := by
    rw [map_eval_toQueryTreePMF]
    exact hD.completeness x i
  soundness x i w hw := by
    rw [map_eval_toQueryTreePMF]
    exact hD.soundness x i w hw

/-- Every `IsAdaptiveRelaxedLDC` embeds as an `IsAdaptiveTreeLDC` with identical parameters. -/
theorem IsAdaptiveRelaxedLDC.toAdaptiveTreeLDC [Fintype P] [Finite B]
    [DecidableEq B] [DecidableEq A] {C : (ι → A) → P → B} {q : ℕ} {δ ε_c s : ℝ}
    (hC : IsAdaptiveRelaxedLDC C q δ ε_c s) :
    IsAdaptiveTreeLDC C q δ ε_c s := by
  let := Fintype.ofFinite B
  exact let ⟨_, hD⟩ := hC; ⟨_, hD.toTreeTargetDecoder⟩

/-- Compiling a coin-free `q`-query-bounded oracle program with `toQueryTreePMF` recovers its
deterministic query tree `Cslib.QueryTree.ofOracleComp` as a point mass. -/
theorem toQueryTreePMF_interpret_query {P B α : Type} [Fintype B]
    (q : ℕ) (p : OracleComp (fun _ : P => B) α) (hq : p.IsQueryBounded q) :
    toQueryTreePMF q (OracleComp.interpret ProbOracleComp.query p)
        (ProbOracleComp.isCostBounded_interpret_query hq) =
      PMF.pure (QueryTree.ofOracleComp p hq) := by
  have hfix (r : OracleComp (fun _ : P => B) α)
      (ω : ProbOracleComp.Coins (OracleComp.interpret ProbOracleComp.query r)) :
      ProbOracleComp.fixCoins (OracleComp.interpret ProbOracleComp.query r) ω = r := by
    induction r with
    | pure _ => rfl
    | liftBind j cont ih =>
      exact congrArg (PFunctor.FreeM.liftBind j) (funext fun b => ih b (ω b))
  have htree {p₁ p₂ : OracleComp (fun _ : P => B) α} (h : p₁ = p₂)
      (h₁ : p₁.IsQueryBounded q) (h₂ : p₂.IsQueryBounded q) :
      QueryTree.ofOracleComp p₁ h₁ = QueryTree.ofOracleComp p₂ h₂ := by
    subst h
    rfl
  have hconst : (fun ω : ProbOracleComp.Coins (OracleComp.interpret ProbOracleComp.query p) =>
      QueryTree.ofOracleComp
        (ProbOracleComp.fixCoins (OracleComp.interpret ProbOracleComp.query p) ω)
        (ProbOracleComp.isQueryBounded_fixCoins
          (ProbOracleComp.isCostBounded_interpret_query hq) ω)) =
      Function.const _ (QueryTree.ofOracleComp p hq) :=
    funext fun ω => htree (hfix p ω) _ hq
  rw [toQueryTreePMF, hconst, PMF.map_const]

end Decoders

end

/-! ### Boundary witnesses -/

section Witnesses

-- Boundary 1: coin-only program at budget `q = 0` emits the empty trace and uniform output.
private example (y : Unit → Bool) :
    let prog : ProbOracleComp (fun _ : Unit => Bool) Bool :=
      ProbOracleComp.sample (ProbComp.uniform Bool)
    let hq : prog.IsQueryBounded 0 := ProbOracleComp.IsQueryBounded.sample _
    (toQueryTreePMF 0 prog hq).map (fun t => (t.queryList y, t.eval y)) =
      (uniformOfFintype Bool).map ([], ·) := by
  intro prog hq
  rw [map_queryList_eval_toQueryTreePMF]
  simp only [prog, decodeTraceLaw_sample, ProbComp.eval_uniform]

-- Boundary 2: early return inside budget `q = 2` (returns immediately with trace `[]` on `true`,
-- queries `()` once with trace `[()]` on `false`).
private example (y : Unit → Bool) :
    let prog : ProbOracleComp (fun _ : Unit => Bool) Bool := do
      let b ← ProbOracleComp.sample (ProbComp.uniform Bool)
      if b then pure false else ProbOracleComp.query ()
    let hq : prog.IsQueryBounded 2 :=
      ((ProbOracleComp.IsQueryBounded.sample _).bind fun b => by
        cases b
        · exact ProbOracleComp.IsQueryBounded.query ()
        · exact .pure false 1).mono (by omega)
    (toQueryTreePMF 2 prog hq).map (fun t => (t.queryList y, t.eval y)) =
      (uniformOfFintype Bool).map fun b => if b then ([], false) else ([()], y ()) := by
  intro prog hq
  rw [map_queryList_eval_toQueryTreePMF, PMF.map]
  simp only [prog, decodeTraceLaw_bind, decodeTraceLaw_sample, ProbComp.eval_uniform, PMF.bind_map,
    Function.comp_def]
  refine congrArg _ (funext fun b => ?_)
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, decodeTraceLaw_pure, decodeTraceLaw_query,
    PMF.pure_map, List.nil_append]

-- Boundary 3: repeated read of `i` preserves multiplicity `[i, i]` and has query cost `2`.
private example {P : Type} [DecidableEq P] (i : P) (y : P → Bool) :
    let prog : ProbOracleComp (fun _ : P => Bool) Bool := do
      let a ← ProbOracleComp.query i
      let b ← ProbOracleComp.query i
      pure (a && b)
    let hq : prog.IsQueryBounded 2 :=
      ((ProbOracleComp.IsQueryBounded.query (spec := fun _ : P => Bool) i).bind fun a =>
        (ProbOracleComp.IsQueryBounded.query (spec := fun _ : P => Bool) i).bind fun b =>
          .pure (a && b) 0).mono (by omega)
    (toQueryTreePMF 2 prog hq).map (fun t => (t.queryList y, t.eval y)) =
        PMF.pure ([i, i], y i && y i) ∧
      (∑' t, toQueryTreePMF 2 prog hq t * ((t.queryList y).count i : ℝ≥0∞)) = 2 ∧
      ¬ prog.IsQueryBounded 1 := by
  intro prog hq
  have htrace : (toQueryTreePMF 2 prog hq).map (fun t => (t.queryList y, t.eval y)) =
      PMF.pure ([i, i], y i && y i) := by
    rw [map_queryList_eval_toQueryTreePMF]
    simp [prog]
  refine ⟨htrace, ?_, ?_⟩
  · rw [← expectedReads_eq_tsum_toQueryTreePMF, expectedReads_eq_tsum_decodeTraceLaw,
      ← map_queryList_eval_toQueryTreePMF 2 prog hq y, htrace]
    simp [one_add_one_eq_two]
  · intro h1
    have hle := IsCostBounded.liftBind_iff.mp h1
    have hle2 := IsCostBounded.liftBind_iff.mp (hle.2 true)
    simp at hle hle2

-- Boundary 4: adaptive program choosing its second query from the first answer and sampling a coin
-- after the first query.
private example (y : Fin 3 → Bool) :
    let prog : ProbOracleComp (fun _ : Fin 3 => Bool) (Bool × Bool) := do
      let a ← ProbOracleComp.query (0 : Fin 3)
      let c ← ProbOracleComp.sample (ProbComp.uniform Bool)
      let b ← ProbOracleComp.query (if a then (1 : Fin 3) else 2)
      pure (b, c)
    let hq : prog.IsQueryBounded 2 :=
      ((ProbOracleComp.IsQueryBounded.query (spec := fun _ : Fin 3 => Bool) 0).bind fun a =>
        (ProbOracleComp.IsQueryBounded.sample (spec := fun _ : Fin 3 => Bool) _).bind fun c =>
          (ProbOracleComp.IsQueryBounded.query (spec := fun _ : Fin 3 => Bool)
              (if a then 1 else 2)).bind fun b =>
            .pure (b, c) 0).mono (by omega)
    (toQueryTreePMF 2 prog hq).map (fun t => (t.queryList y, t.eval y)) =
      (uniformOfFintype Bool).map fun c =>
        ([0, if y 0 then 1 else 2], (y (if y 0 then 1 else 2), c)) := by
  intro prog hq
  rw [map_queryList_eval_toQueryTreePMF]
  simp [prog, Function.comp_def, PMF.map]

end Witnesses

end Cslib.Code
