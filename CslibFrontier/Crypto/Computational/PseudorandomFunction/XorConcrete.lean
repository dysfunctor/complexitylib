/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Tactic.PMFSwap

/-!
# Concrete one-query PRF theorems for pointwise key-XOR

Pointwise bitwise key-XOR `fun key query => List.zipWith xor key query` implements a fresh uniform
`n`-bit output on every valid `inLen n`-bit query whenever `n ≤ inLen n`. Every `1`-query
distinguisher therefore has exact `0` distinguishing advantage between `List.zipWith xor` and a
random function of signature `(inLen n, n)`.

## Main results

* `Cslib.Crypto.PRF.eval_prfRealGame_zipWithXor_eq_ideal`: exact law equality on any `1`-query
  oracle computation between `List.zipWith xor` with a uniform `n`-bit key and a uniform
  `(inLen n, n)` random function when `n ≤ inLen n`.
* `Cslib.Crypto.PRF.advantage_prf_zipWithXor_oneQuery_eq_zero`: exact `0` advantage for any
  `1`-query adversary.
* `Cslib.Crypto.PRF.prf_zipWithXor_indistinguishableWithin_oneQuery`: `Game.IndistinguishableWithin`
  certificate for `q ≤ 1 ∧ Game.WithinQueries n q D` at error `0`.
-/

public section

namespace Cslib.Crypto.PRF

open Probability

private theorem map_prfOracle_zipWithXor_eq_randomFunctionOracle (inLen : ℕ → ℕ)
    {n : ℕ} (hFits : n ≤ inLen n) (query : List Bool) :
    (BitString.uniformList n).map
        (fun key => prfOracle (List.zipWith xor) (inLen n) key query) =
      (PMF.uniformOfFintype (BitString (inLen n) → BitString n)).map
        (fun table => randomFunctionOracle (inLen n) table query) := by
  by_cases hq : query.length = inLen n
  · have hreal :
        (BitString.uniformList n).map
            (fun key => prfOracle (List.zipWith xor) (inLen n) key query) =
          BitString.uniformList n := by
      have hcongr :
          (BitString.uniformList n).map
              (fun key => prfOracle (List.zipWith xor) (inLen n) key query) =
            (BitString.uniformList n).map (fun key => List.zipWith xor key (query.take n)) := by
        refine PMF.map_congr_on_support _ _ _ fun key hk => ?_
        have hkl := BitString.length_of_mem_support_uniformList hk
        have htake : List.zipWith xor key query = List.zipWith xor key (query.take n) := by
          rw [← List.take_of_length_le (show (List.zipWith xor key query).length ≤ n by simp [hkl]),
            List.take_zipWith, List.take_of_length_le hkl.le]
        simp [prfOracle, hq, htake]
      have hqt : (query.take n).length = n := by simp [hq, hFits]
      rw [hcongr]
      simpa only [hqt] using BitString.uniformList_map_zipWith_xor (query.take n)
    have hideal :
        (PMF.uniformOfFintype (BitString (inLen n) → BitString n)).map
            (fun table => randomFunctionOracle (inLen n) table query) =
          BitString.uniformList n := by
      simp only [randomFunctionOracle, hq, ↓reduceIte]
      rw [show (fun table : BitString (inLen n) → BitString n =>
          List.ofFn (table (BitString.ofList (inLen n) query))) =
        List.ofFn ∘ (fun table => table (BitString.ofList (inLen n) query)) from rfl,
        ← PMF.map_comp, ← PMF.pi_uniformOfFintype, PMF.pi_map_eval]
      rfl
    exact hreal.trans hideal.symm
  · simp only [prfOracle, randomFunctionOracle, hq, ↓reduceIte]
    exact (PMF.map_const _ []).trans (PMF.map_const _ []).symm

private theorem eval_bind_unifFin_run {Ω α : Type} (μ : PMF Ω)
    (f : Ω → List Bool → List Bool) (k : ℕ)
    (cont : probOracleSpec (fun _ : Unit × List Bool => List Bool) (Sum.inl k) →
      FunctionOracleComp Unit α) :
    μ.bind (fun ω => ProbComp.eval
        (ProbOracleComp.run (PFunctor.FreeM.bind (OracleComp.query (Sum.inl k)) cont)
          fun q => pure (f ω q.2))) =
      (ProbComp.eval (ProbComp.unifFin k)).bind fun x =>
        μ.bind fun ω => ProbComp.eval (ProbOracleComp.run (cont x) fun q => pure (f ω q.2)) := by
  rw [PFunctor.FreeM.bind_eq_bind]
  simp only [ProbOracleComp.run, OracleComp.interpret_bind, OracleComp.interpret_query,
    OracleComp.sumHandler, ProbComp.eval_bind, ProbComp.eval_unifFin]
  pmf_swap

private theorem eval_bind_query_zero_run {Ω α : Type} (μ : PMF Ω)
    (f : Ω → List Bool → List Bool) (req : Unit × List Bool)
    (cont : List Bool → FunctionOracleComp Unit α)
    (hzero : ∀ r, (cont r).IsQueryBounded 0) :
    μ.bind (fun ω => ProbComp.eval (ProbOracleComp.run
        (PFunctor.FreeM.bind (OracleComp.query (Sum.inr req)) cont)
        fun q => pure (f ω q.2))) =
      (μ.map fun ω => f ω req.2).bind fun r =>
        ProbComp.eval (ProbOracleComp.run (cont r) fun _ => pure []) := by
  rw [PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ω => ?_)
  rw [PFunctor.FreeM.bind_eq_bind]
  simp only [OracleComp.interpret_bind, OracleComp.interpret_query, OracleComp.sumHandler,
    ProbOracleComp.run, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  exact ProbOracleComp.IsQueryBounded.eval_run_eq_of_zero (hzero _) _ (fun _ => pure [])

/-- Exact law equality on any `1`-query oracle program between pointwise key-XOR `List.zipWith xor`
under a uniform `n`-bit key and a uniform `(inLen n, n)` random function when `n ≤ inLen n`. -/
theorem eval_prfRealGame_zipWithXor_eq_ideal (inLen : ℕ → ℕ) {n : ℕ} (hFits : n ≤ inLen n)
    {α : Type} (prog : FunctionOracleComp Unit α) (hq : prog.IsQueryBounded 1) :
    (BitString.uniformList n).bind (fun key =>
        ProbComp.eval (prog.run fun req =>
          pure (prfOracle (List.zipWith xor) (inLen n) key req.2))) =
      (PMF.uniformOfFintype (BitString (inLen n) → BitString n)).bind fun table =>
        ProbComp.eval (prog.run fun req => pure (randomFunctionOracle (inLen n) table req.2)) := by
  induction prog using OracleComp.induction with
  | pure a => simp [ProbOracleComp.run_pure, ProbComp.eval_pure, PMF.bind_const]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind] at hq
    obtain ⟨_, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hq
    rcases q with k | req
    · simp only [Sum.elim_inl] at hcont
      rw [eval_bind_unifFin_run _ _ k cont, eval_bind_unifFin_run _ _ k cont]
      exact congrArg (PMF.bind _) (funext fun x => ih x (hcont x))
    · simp only [Sum.elim_inr] at hcont
      rw [eval_bind_query_zero_run _ _ req cont hcont,
        eval_bind_query_zero_run _ _ req cont hcont,
        map_prfOracle_zipWithXor_eq_randomFunctionOracle inLen hFits req.2]

/-- Every `1`-query adversary has exact `0` distinguishing advantage between `List.zipWith xor`
and a uniform random function of signature `(inLen n, n)` when `n ≤ inLen n`. -/
theorem advantage_prf_zipWithXor_oneQuery_eq_zero (inLen : ℕ → ℕ) {n : ℕ}
    (hFits : n ≤ inLen n) {A : OracleDistinguisher} (hq : (A n []).IsQueryBounded 1) :
    Game.advantage (ProbComp.eval (prfRealGame inLen (List.zipWith xor) A n))
      (ProbComp.eval (prfIdealGame inLen id A n)) = 0 := by
  simp only [prfRealGame, prfIdealGame, id_eq, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_uniform]
  rw [eval_prfRealGame_zipWithXor_eq_ideal inLen hFits (A n []) hq, Game.advantage_self]

/-- **Exact `0`-advantage `1`-query PRF theorem for `List.zipWith xor`:** whenever
`∀ n, n ≤ inLen n`, every distinguisher making at most `1` external query has distinguishing
advantage `0` between `List.zipWith xor` and a random function of signature `(inLen n, n)`. -/
theorem prf_zipWithXor_indistinguishableWithin_oneQuery (inLen : ℕ → ℕ)
    (hFits : ∀ n, n ≤ inLen n) :
    Game.IndistinguishableWithin
      (fun D n => ProbComp.eval (prfRealGame inLen (List.zipWith xor) D n))
      (fun D n => ProbComp.eval (prfIdealGame inLen id D n))
      (fun n q D => q ≤ 1 ∧ Game.WithinQueries n q D) (fun _ _ => 0) := by
  intro n _ D ⟨hq1, hq⟩
  exact (advantage_prf_zipWithXor_oneQuery_eq_zero inLen (hFits n) (hq.mono hq1)).le

end Cslib.Crypto.PRF
