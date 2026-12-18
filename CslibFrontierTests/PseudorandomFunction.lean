/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Crypto.Computational.PseudorandomFunction.GuardedGame
import CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomOracle
import CslibFrontier.Crypto.Computational.PseudorandomFunction.RandomizedPrefixFree
import CslibFrontier.Probability.PMF.Support

namespace CslibFrontierTests.PseudorandomFunction

open Cslib Cslib.Crypto Cslib.Crypto.PRF Cslib.Probability Turing.MultiTapeTM

-- The parameterized predicate has concrete uniform witnesses with unbounded auxiliary input.
example : IsOraclePPT (Operation := Unit) encBits (fun n word =>
    pure (List.replicate n false ++ word.reverse)) := by fun_prop

example : IsOraclePPT (Operation := Bool) encBool (fun n word =>
    pure (decide (word.length ≤ n))) := by fun_prop

-- The ideal game has a PPT realization for a concrete adaptive oracle distinguisher.
example :
    IsPPT encBool (fun n _ => prfIdealGame id id (fun m word =>
      pure (decide (word.length ≤ m))) n) :=
  isPPT_prfIdealGame (by fun_prop)

-- A rejected request returns an empty reply, and repeated accepted requests keep their order.
example :
    wordQueryRunDist (fun word => word ++ [false])
      (ProbOracleComp.simulate
          (guardFunctionOracleQuery (fun word => word.length == 1) (List.take 1))
        (do
          let replies ← [[false], [], [true], [false]].mapM fun word =>
            id <$> ProbOracleComp.query ((), word)
          return (replies, replies.length))) =
      PMF.pure (([[false], [], [true], [false]], 4), [[false], [true], [false]]) := by
  rw [wordQueryRunDist_simulate_guard, wordQueryRunDist_mapM_query_pure, PMF.pure_map]
  rfl

-- A zero-cap guard is still certified when the underlying program queries the oracle.
example :
    IsOraclePPT (Operation := Unit) encBits (fun _ aux => ProbOracleComp.simulate
      (guardFunctionOracleQuery (fun word => word.length == 1) (List.take 0))
      (List.take 1 <$> ProbOracleComp.query ((), aux))) :=
  isOraclePPT_simulate_guardFunctionOracleQuery
    ((IsOraclePPTOn.query_take () (ComputableInPolyTime.snd encUnary encBits)
      (ComputableInPolyTime.const 1)).isOraclePPT) (by fun_prop) (ComputableInPolyTime.const 0)

-- The ideal comparison also applies at a reply width larger than the security parameter.
example :
    let guard := fun _ (word : List Bool) => word.length == 1
    let A : OracleDistinguisher := fun _ _ => do
      let first ← ProbOracleComp.query ((), [false])
      let rejected ← ProbOracleComp.query ((), [])
      let again ← ProbOracleComp.query ((), [false])
      return rejected.isEmpty && first.length == 2 && first == again
    ProbComp.eval (prfIdealGameOn (fun _ _ => true) (fun _ => 2)
      (fun n aux => ProbOracleComp.simulate
        (guardFunctionOracleQuery (guard n) (List.take 2)) (A n aux)) 1) =
      PMF.pure true := by
  intro guard A
  rw [eval_prfIdealGameOn_simulate_guard (fun _ _ => rfl), prfIdealGameOn, ProbComp.eval_map]
  change (ProbComp.eval (((A 1 []).runState
    fun req => cachedRandomFunctionOracle (guard 1) 2 req.2).run [])).map Prod.fst = _
  simp only [ProbOracleComp.eval_runState, cachedRandomFunctionOracle, eval_cachedSamplerOracle,
    BitString.eval_sampleList, A, guard, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    PMF.map_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun first hfirst => ?_
  change first ∈ ((BitString.uniformList 2).map
    (fun reply => (reply, [([false], reply)]))).support at hfirst
  obtain ⟨reply, hreply, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hfirst
  simp [cachedDistOracle, memoize, BitString.length_of_mem_support_uniformList hreply]

-- The guard preserves shorter real replies and rejects the empty word locally.
example :
    let guard := fun _ (word : List Bool) => word.length == 1
    let family := fun (_ : List Bool) (word : List Bool) => [word.headD false]
    let A : OracleDistinguisher := fun _ _ => do
      let accepted ← ProbOracleComp.query ((), [true])
      let rejected ← ProbOracleComp.query ((), [])
      return (accepted == [true]) && rejected.isEmpty
    ProbComp.eval (prfRealGameOn (fun _ _ => true) family
      (fun n aux => ProbOracleComp.simulate
        (guardFunctionOracleQuery (guard n) (List.take 2)) (A n aux)) 1) =
      PMF.pure true := by
  intro guard family A
  rw [eval_prfRealGameOn_simulate_guard (fun _ _ => rfl) (fun _ _ _ _ => by simp [family]),
    prfRealGameOn, ProbComp.eval_bind]
  refine PMF.bind_eq_pure_of_forall_mem_support fun key _ => ?_
  simp [A, guard, family, prfOracleOn, ProbOracleComp.run_bind, ProbOracleComp.run_query]

private noncomputable def repeatQuery (n : ℕ) (_ : List Bool) : FunctionOracleComp Unit Bool := do
  let word ← ProbOracleComp.sample (BitString.sampleList n)
  let first ← ProbOracleComp.query ((), word)
  let bit ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let second ← ProbOracleComp.query ((), word)
  return (first == second) && bit

-- A private random query gets a consistent answer; intervening private randomness stays fresh,
-- and the executable list cache produces the same uniform distribution.
example (n : ℕ) :
    ProbComp.eval (prfIdealGame id id repeatQuery n) = PMF.uniformOfFintype Bool ∧
      ProbComp.eval (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (fun request => cachedRandomFunctionOracle (·.length == n) n request.2))
            (repeatQuery n [])).run []) =
        PMF.uniformOfFintype Bool := by
  have h : ProbComp.eval (prfIdealGame id id repeatQuery n) = PMF.uniformOfFintype Bool := by
    simp only [prfIdealGame, id_eq, ProbOracleComp.run, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbOracleComp.eval_interpret]
    simpa [repeatQuery, OracleComp.interpret_bind, ProbOracleComp.interpret_sample] using
      (show OracleComp.interpret ProbComp.unifOracle (ProbComp.uniform Bool) =
        PMF.uniformOfFintype Bool from ProbComp.eval_uniform Bool)
  exact ⟨h, (prfIdealGame_eq_cached repeatQuery n).symm.trans h⟩

-- Malformed words neither sample an answer nor alter even a preassigned cache.
example (cache : List (List Bool × List Bool)) :
    cachedRandomFunctionOracle (·.length == 2) 2 [] cache = pure ([], cache) := by
  simp [cachedRandomFunctionOracle, cachedSamplerOracle]

-- Duplicate preassigned keys use their first entry and do not resample.
example : cachedRandomFunctionOracle (·.length == 1) 1 [false]
    [([false], [true]), ([false], [false])] =
      pure ([true], [([false], [true]), ([false], [false])]) := by
  simp [cachedRandomFunctionOracle, cachedSamplerOracle, memoize]

-- A purported family must produce valid-width answers, even if it has a trivial evaluator.
example : ¬ PseudorandomFunction (fun _ _ => []) := by
  intro h
  have := h.length_eq [false] [false] rfl
  simp at this

-- Appending an independent random suffix to one-bit messages is prefix-free on that domain,
-- including at security parameter zero, where the empty message would encode to the empty word.
example {F : List Bool → List Bool → List Bool}
    (hF : PrefixFreePseudorandomFunctionOn (fun n q => q.length == 1 + n) id F) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (randomizedPrecompositionRealGame BitString.sampleList
        (fun _ q => q.length == 1) (fun _ key q => q ++ key) F A n))
      (fun A n => ProbComp.eval (prfIdealGameOn (fun _ q => q.length == 1) id A n))
      (IsOraclePPT (Operation := Unit) encBool) := by
  refine randomizedPrecomposition_indistinguishable (ε := fun _ => 0)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ negligible_zero hF
  · intro n
    refine ⟨fun key msg => ?_, fun a b hne => ?_⟩
    · have hm := beq_iff_eq.mp msg.property
      intro hn
      have hlen := congrArg List.length hn
      simp [hm] at hlen
    · have ha := beq_iff_eq.mp a.property
      have hb := beq_iff_eq.mp b.property
      have hempty : {key : List Bool |
          PrefixCompatible (a.val ++ key) (b.val ++ key)} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro key hcompat
        have hlen : (a.val ++ key).length = (b.val ++ key).length := by simp [ha, hb]
        have heq := hcompat.elim (fun h => h.eq_of_length hlen)
          (fun h => (h.eq_of_length hlen.symm).symm)
        exact hne (Subtype.ext (List.append_cancel_right heq))
      rw [hempty]
      simp
  · intro n key hk q hq
    have hkey : key.length = n :=
      BitString.length_of_mem_support_uniformList (by simpa only [BitString.eval_sampleList]
        using hk)
    simp [beq_iff_eq.mp hq, hkey]

end CslibFrontierTests.PseudorandomFunction
