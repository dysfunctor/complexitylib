/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.Spec
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.BoxStage23
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.Complexity

/-!
# Fast all-input evaluation of `AND_K ∘ THR` count tables on multi-tape Turing machines

This module is an **intermediate evaluation step** toward `#13025`, serving the `ACC⁰[m] ∘ THR`
evaluation and SAT pipeline of [Williams2014Thr] (Section 2, Theorems 1.1–1.2) and
[MurrayWilliams2018] (Theorem 1.3); it is not the cited circuit lower bound or full `ACC⁰ ∘ THR`
SAT theorem.

It re-exports the specification and time envelope from `ThrEval.Spec` and proves a native
multi-tape Turing machine upper bound for computing the exact length-`2 ^ n` list
`x.countList : List ℕ` of satisfied-AND counts across all `2 ^ n` inputs in
`BitString.equivFin x.n` order, given an instance `x : SymAndThrInstance` of `M` AND gates, each a
conjunction of at most `K` integer-weight linear threshold gates (`IntLTFCode`) on `n` Boolean
inputs.

In the rectangular matrix-multiplication regime
`(4 * M * (max 1 (M * K)) ^ K) ^ 9 ≤ 2 ^ ((n + 1) / 2)` (with `L.weights.length ≤ n`), the
algorithm splits `n = n₁ + n₂`, radix-sorts upper-half threshold sums into `B = max 1 (M * K)`
buckets (`ThrEval.Buckets`, `ThrEval.BetaScan`), computes bulk satisfied-AND counts via one call
to `Turing.MultiTapeTM.rectMatMul` (`ThrEval.MatrixBoundary`, `ThrEval.BoxStage23`), and adds
exact boundary-bucket corrections. Outside the regime, a streaming brute-force fallback computes
the same `countList` (`ThrEval.Complexity`).

## Main results

* `Cslib.Circuits.Boolean.SymAnd.computableInO_symAndThrCountList`: unconditional native
  `MultiTapeTM` `ComputableInOWithOutput` certificate for `SymAndThrInstance.countList`.

## References

* [R. R. Williams, *New Algorithms and Lower Bounds for Circuits With Linear Threshold Gates*,
  Section 2, Theorems 1.1–1.2][Williams2014Thr]
* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*, Theorem 1.3][MurrayWilliams2018]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open Turing.MultiTapeTM

/-- Intermediate evaluation step toward `#13025` (serving the `ACC⁰[m] ∘ THR` evaluation/SAT
pipeline of [Williams2014Thr], Section 2, Theorems 1.1–1.2, and [MurrayWilliams2018],
Theorem 1.3; not the cited circuit lower bound or full `ACC⁰ ∘ THR` SAT theorem): computes the
`AND_K ∘ THR` all-input count table `SymAndThrInstance.countList` on a native multi-tape Turing
machine via split-half threshold bucketing and `BigO/RectMatMul` in time and space
`O(symAndThrEvalTime c)` (which simplifies via `symAndThrEvalTime_le_of_regime` to
`O((2 ^ n + 1) * (n + K + W + 1) ^ (c + 1))` whenever
`(4 * M * (max 1 (M * K)) ^ K) ^ 9 ≤ 2 ^ ((n + 1) / 2)` and every LTF has at most `n` weights). -/
theorem computableInO_symAndThrCountList :
    ∃ c, ComputableInOWithOutput SymAndThrInstance.countList encSymAndThrInstance (encList encNat)
      (symAndThrEvalTime c) (symAndThrEvalTime c) := by
  obtain ⟨dr, hreg⟩ := ThrEval.computableInO_inFastRegime
  obtain ⟨df, c_rm, hfast⟩ := ThrEval.computableInO_fastEval
  obtain ⟨db, hbrute⟩ := ThrEval.computableInO_bruteEval
  let c := max (max (3 * dr + 1) (max (3 * df + 1) c_rm)) (max (db + 1) (dr + 2))
  have hbound : (fun x =>
      ((encSymAndThrInstance x).length + (x.gates.length + 1) * (ThrEval.metaW x + 1) ^ dr) +
      (if ThrEval.inFastRegime x then
        ThrEval.fastBox df x + rectMatMulTime c_rm (ThrEval.matMulInputOf x)
       else (2 ^ x.n + 1) * ((encSymAndThrInstance x).length + x.n + 1) ^ db)) ≼
      symAndThrEvalTime c :=
    ⟨65 ^ c * 1000, ThrEval.symAndThr_combined_bound le_rfl⟩
  refine ⟨c, ((hreg.ite hfast hbrute).of_enc_eq fun x => congrArg (encList encNat) ?_).weaken
    hbound hbound⟩
  split_ifs with h
  · exact (ThrEval.fastEval_eq_countList x ((ThrEval.inFastRegime_eq_true_iff x).mp h).2).symm
  · exact (ThrEval.bruteEval_eq_countList x).symm

end Cslib.Circuits.Boolean.SymAnd
