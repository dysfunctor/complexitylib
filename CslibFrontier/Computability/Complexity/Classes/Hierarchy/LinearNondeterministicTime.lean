/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Foundations.Data.Nat.LogStar
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LinearNondeterministicTime.LazyDiagonal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.LogStar

/-!
# Sharp linear-time nondeterministic hierarchy via transcript lazy diagonalization

Proves the tight nondeterministic linear-time hierarchy
`NTIME encBits id ⊊ NTIME encBits (fun n => n * g n)` for every monotone, unbounded function
`g : ℕ → ℕ` computable from binary to unary in polynomial time, and instantiates the `log*`-gap
corollary `NTIME encBits id ⊊ NTIME encBits (fun n => n * (Nat.logStar n + 1))` required by
Paul–Pippenger–Szemerédi–Trotter (FOCS 1983) [PaulPippengerSzemerediTrotter1983] (following
[Cook1973], [SeiferasFischerMeyer1978], and [Zak1983]).

Standard deterministic universal simulation (`O(T log T)`) cannot stay inside `O(n · log* n)` when
simulating an `O(n)`-time verifier. Instead, below the lazy-diagonal horizon, the nondeterministic
verifier guesses both the simulated verifier's certificate `v` and its step-by-step transition-index
transcript `τ` of length `≤ T`, and checks `τ` in `O(|raw| + D · |τ| + (T + 1) · poly(D))` time
with **zero `log T` factor** via three linear-time streaming checks:

1. **Control, table, and output check (`checkCtrl`):** a single
   `ComputableInOWithOutput.streamFold_pair_final` pass over `τ` verifying initial state, canonical
   first-match transition lookup `d.table.find?`, binary symbol range `{none, some 0, some 1}`,
   tape-count arity, `OutputSummary` acceptance `[eBit true]`, and halting.
2. **Input-tape check (`checkInTape`):** `ComputableInOWithOutput.streamFold` extracts the flat
4-bit stream
   of `(expectedRead, inputMove)` operations, stripped of framing by a 2-state transducer and
   verified by a native 1-work-tape machine (`OneWorkTape.Seg`) that copies the input word onto
   cells `1 .. |raw|` and tracks the left sentinel with a 1-bit control flag in `O(|raw| + |τ|)`
   time.
3. **Work-tape checks (`checkAllWorkTapes`):** `ComputableInOWithOutput.iterate` loops over
   `j = 0 .. d.tapes - 1`, extracting each flat 6-bit stream of `(expectedRead, writeAct, headMove)`
   ops via `ComputableInOWithOutput.streamFold` and replaying it directly on a native 1-work-tape
   machine in
   `O(|τ|)` time.

With fourth-root scaling `f m = ⌊(g (m - 1)) ^ (1/4)⌋ + 1` (computed in unary via filtering
`List.range (g (m - 1) + 1)`) and short-description guard `(|code| + 1) ^ K ≤ f |w|`, total
nondeterministic verification time on length `n` is `O(n · f(n + 1)^4) = O(n · g n)`.

## Main results

* `Cslib.Complexity.NTIME_id_ssubset_NTIME_of_unbounded`:
  `NTIME encBits id ⊂ NTIME encBits (fun n => n * g n)` for any monotone, unbounded `g` computable
  from binary to unary in polynomial time.
* `Cslib.Complexity.NTIME_id_ssubset_NTIME_mul_logStar`:
  `NTIME encBits id ⊂ NTIME encBits (fun n => n * (Nat.logStar n + 1))`.

## Implementation notes

The proof is organized into five cohesive submodules under
`CslibFrontier.Computability.Complexity.Classes.Hierarchy.LinearNondeterministicTime`:

* `FrameCheck`: frame-stripping transducer, linear-time frame-length cap checker
  (`checkMaxFrameLen_inO`), and fixed 2-bit codecs.
* `TapeReplay`: native 1-work-tape replay checkers (`simWorkTape_inO`, `simInTape_inO`).
* `Transcript`: transition-index transcript verifier (`validTranscript`) and its soundness and
  completeness with respect to `Universal.simulate`.
* `TranscriptComplexity`: zero-`log T` `ComputableInOWithOutput` certificate
  (`validTranscript_inO`).
* `LazyDiagonal`: fourth-root scaling, diagonal language `linLazyLanguage`, lower bound
  `∉ NTIME encBits id`, and upper bound `∈ NTIME encBits (fun n => n * g n)`.

## References

* [S. A. Cook, *A hierarchy for nondeterministic time complexity*][Cook1973]
* [W. J. Paul, N. Pippenger, E. Szemerédi, W. T. Trotter, *On determinism versus
  non-determinism and related problems*, FOCS 1983][PaulPippengerSzemerediTrotter1983]
* [J. I. Seiferas, M. J. Fischer, A. R. Meyer, *Separating nondeterministic time complexity
  classes*][SeiferasFischerMeyer1978]
* [S. Žák, *A Turing machine time hierarchy*][Zak1983]
-/

public section

namespace Cslib.Complexity

open _root_.Turing.MultiTapeTM Filter

/-- **Sharp linear-time nondeterministic hierarchy:** for every monotone, unbounded function
`g : ℕ → ℕ` computable from binary to unary in polynomial time,
`NTIME encBits id ⊂ NTIME encBits (fun n => n * g n)`.

Note that `hg : ComputableInPolyTime g encNat encUnary` forces `g n ≤ poly(log n)` (since a binary
input of value `n` has bit-length `O(log n)` and the unary output has length `g n`). Faster
unbounded `g` follow immediately by `NTIME_mono`. -/
theorem NTIME_id_ssubset_NTIME_of_unbounded {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encNat encUnary) (hmono : Monotone g)
    (htend : Tendsto g atTop atTop) :
    NTIME encBits id ⊂ NTIME encBits (fun n => n * g n) := by
  refine ⟨NTIME_mono_of_eventually_le ?_, fun hsub => ?_⟩
  · filter_upwards [tendsto_atTop.mp htend 1] with n hn
    simpa only [id_eq] using Nat.le_mul_of_pos_right n hn
  · obtain ⟨K_desc, c_H, hmem⟩ := LinearNTIME.exists_linLazyLanguage_mem_NTIME hg hmono htend
    exact LinearNTIME.linLazyLanguage_notMem_NTIME_id htend K_desc c_H (hsub hmem)

/-- **`log*`-gap linear nondeterministic time hierarchy** ([SeiferasFischerMeyer1978], [Zak1983],
as used by [PaulPippengerSzemerediTrotter1983]):
`NTIME encBits id ⊂ NTIME encBits (fun n => n * (Nat.logStar n + 1))`. -/
theorem NTIME_id_ssubset_NTIME_mul_logStar :
    NTIME encBits id ⊂ NTIME encBits (fun n => n * (Nat.logStar n + 1)) :=
  NTIME_id_ssubset_NTIME_of_unbounded
    (ComputableInPolyTime.unary_add' ComputableInPolyTime.binary_logStar (.const 1))
    (fun _ _ h => Nat.add_le_add_right (Nat.logStar_mono h) 1)
    (by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨Nat.twoTower b, fun n hn =>
        (Nat.logStar_twoTower b ▸ Nat.logStar_mono hn).trans (Nat.le_succ _)⟩)

end Cslib.Complexity
