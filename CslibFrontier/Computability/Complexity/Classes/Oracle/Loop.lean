/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Loops of oracle questions

A loop whose rounds each ask one question with an answer computable in polynomial time relative
to an oracle language `A`, and then update a state in polynomial time, is itself
polynomial time relative to `A`, provided it runs a polynomial number of rounds and its states stay
polynomially long (`Cslib.Complexity.ComputableInPolyTimeWithOracle.iterate`). The question of
a round may depend on the state, so later questions may depend on earlier answers. The size bound
is an invariant that has to hold whatever the answers are, since the certificate of polynomial
time covers every oracle.

The word of the first `n a` bits `g (a, i)` is such a loop
(`Cslib.Complexity.ComputableInPolyTimeWithOracle.map_range`), and so is binary search.

## Main results

* `Cslib.Complexity.ComputableInPolyTimeWithOracle.iterate`.
* `Cslib.Complexity.ComputableInPolyTimeWithOracle.map_range`.
-/

public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM

variable {α : Type} {A : Set (List Bool)} {input : α ↪ List Bool}

/-- **Loops of oracle questions.** Suppose the answer `g q` to a question `q`, of any type `γ`, is
computable in polynomial time relative to `A`, the question `req (a, s)` and the update
`upd ((a, s), b)` of the state `s` by the answer `b` are computable in polynomial time, and the
number of rounds `n a` is computable in unary. If an invariant, preserved by the update with every
answer, bounds the states polynomially, then running `n a` rounds from `init a` is polynomial time
relative to `A`. -/
theorem ComputableInPolyTimeWithOracle.iterate {β γ σ : Type} {encβ : β ↪ List Bool}
    {encγ : γ ↪ List Bool} {encσ : σ ↪ List Bool} {g : β → γ} {req : α × σ → β}
    {upd : (α × σ) × γ → σ} {init : α → σ} {n : α → ℕ}
    (hg : ComputableInPolyTimeWithOracle A g encβ encγ)
    (hreq : ComputableInPolyTime req (encProd input encσ) encβ)
    (hupd : ComputableInPolyTime upd (encProd (encProd input encσ) encγ) encσ)
    (hinit : ComputableInPolyTime init input encσ)
    (hn : ComputableInPolyTime n input encUnary)
    (inv : α → ℕ → σ → Prop) (hbase : ∀ a, inv a 0 (init a))
    (hpreserve : ∀ a i s b, i < n a → inv a i s → inv a (i + 1) (upd ((a, s), b)))
    {size : α → ℕ} (hsize : PolyBounded (fun a => (input a).length) size)
    (hbound : ∀ a i s, i ≤ n a → inv a i s → (encσ s).length ≤ size a) :
    ComputableInPolyTimeWithOracle A
      (fun a => (fun s => upd ((a, s), g (req (a, s))))^[n a] (init a)) input encσ := by
  obtain ⟨prog, hprogCert, hprog⟩ := hg
  let step : α → σ → WordQueryComp Unit σ := fun a s =>
    (fun b => upd ((a, s), b)) <$> prog (req (a, s))
  have hstep : IsOraclePPTOn (encProd input encσ) encσ
      (fun pair => OracleComp.interpret ProbOracleComp.query (step pair.1 pair.2)) := by
    simpa only [step, OracleComp.interpret_map] using
      (hprogCert.isOraclePPTOn.preprocess hreq).map_with
        (f := fun (pair : α × σ) b => upd (pair, b)) hupd
  have hit := IsOraclePPTOn.iterateWith_spec (input := input) (stateEncoding := encσ)
    (count := n) (initial := init) (step := fun a s =>
      OracleComp.interpret ProbOracleComp.query (step a s))
    hn hinit hstep inv hbase
    (fun a i s hi hs next hnext => by
      simp only [step, OracleComp.interpret_map] at hnext
      obtain ⟨b, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact hpreserve a i s b hi hs)
    hsize hbound
  refine ⟨fun a => OracleComp.iterate (n a) (step a) (init a), ?_, fun a => ?_⟩
  · refine IsOraclePPTOn.isOraclePolyTimeOn ?_
    simpa only [OracleComp.interpret_iterate] using hit.1
  · rw [OracleComp.interpret_id_iterate]
    simp only [step, OracleComp.interpret_map, hprog]
    rfl

/-- The word built by `k` rounds, each appending the next bit, is the list of the first `k`
bits. -/
private theorem iterate_append_bit (g : ℕ → Bool) (k : ℕ) :
    (fun s : List Bool => s ++ [g s.length])^[k] [] = (List.range k).map g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, List.range_succ, List.map_append, List.length_map,
      List.length_range, List.map_singleton]

/-- **Polynomially many oracle bits.** If `g (a, i)` is computable in polynomial time relative to
`A`, with the index `i` in unary, and the count `n a` is computable in polynomial time in unary,
then the word `[g (a, 0), …, g (a, n a - 1)]` is computable in polynomial time relative to `A`. -/
theorem ComputableInPolyTimeWithOracle.map_range {g : α × ℕ → Bool} {n : α → ℕ}
    (hg : ComputableInPolyTimeWithOracle A g (encProd input encUnary) encBool)
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTimeWithOracle A (fun a => (List.range (n a)).map fun i => g (a, i))
      input encBits := by
  have := iterate (encσ := encBits) (inv := fun _ i s => s.length = i) hg
    (req := fun pair : α × List Bool => (pair.1, pair.2.length)) (by fun_prop)
    (upd := fun p : (α × List Bool) × Bool => p.1.2 ++ [p.2]) (by fun_prop)
    (ComputableInPolyTime.const []) hn (fun _ => rfl) (fun a i s b _ hs => by simp [hs])
    hn.polyBounded_length (fun a i s hi hs => by simpa [encUnary_apply, hs] using hi)
  have heq : (fun a => (List.range (n a)).map fun i => g (a, i)) =
      fun a => (fun s : List Bool => s ++ [g (a, s.length)])^[n a] [] :=
    funext fun a => (iterate_append_bit (fun i => g (a, i)) (n a)).symm
  rw [heq]
  exact this

end Cslib.Complexity
