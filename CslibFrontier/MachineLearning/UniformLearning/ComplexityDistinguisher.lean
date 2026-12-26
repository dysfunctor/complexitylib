/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Decoding
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords
public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Basic
public import CslibFrontier.MachineLearning.UniformLearning.Basic
public import CslibFrontier.MachineLearning.UniformLearning.MembershipOracle
public import Mathlib.Algebra.BigOperators.Expect
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
import CslibFrontier.Computability.Complexity.Classes.Padding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Computability.Probabilistic.Oracle.Time.Clocked
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Non-trivial learners give complexity distinguishers

A class `C` is given by a set `C n` of Boolean functions on `n` bits for every `n`. A *learner* for
`C` [OliveiraSanthanam2017, Definition 1] is a randomized oracle machine that, on the input `1 ^ n`
and with membership queries to a target `f`, outputs a Boolean circuit
(`Cslib.MachineLearning.UniformLearning.HasOracleLearner`): it halts within `T n` steps against
every membership oracle, and for every `f ∈ C n` the circuit it outputs has error at most `ε n`
under the uniform distribution, except with probability at most `δ n`. Learners are *non-trivial*
(`Cslib.MachineLearning.UniformLearning.HasNontrivialLearner`) when `ε n = 1 / 2 - 1 / n ^ k` for
some fixed `k`, `δ n = 1 / n`, and `T n = 2 ^ n / n ^ ω(1)`. A *complexity distinguisher*
[OliveiraSanthanam2017, Definition 9] is a randomized oracle algorithm that outputs `true` with
probability at most `1 / 3` on every member of `C n`, and with probability at least `2 / 3` on a
uniformly random function
(`Cslib.MachineLearning.UniformLearning.IsComplexityDistinguisher`).

**The theorem** [OliveiraSanthanam2017, Theorem 8, (1) ⇒ (5)]: a class with non-trivial learners
has a complexity distinguisher running in time `2 ^ O(n)`
(`Cslib.MachineLearning.UniformLearning.HasNontrivialLearner.exists_isComplexityDistinguisher`).
The source states it for `C[poly(n)]` with `C` a typical circuit class; nothing about the class is
used, so it is stated for every family `C`, which includes each `C[s]`.

The distinguisher runs the learner, queries all `2 ^ n` points, and outputs `false` when the
circuit it got agrees with the target on at least a `1 / 2 + 1 / n ^ k` fraction of them. The
printed proof of this implication places the threshold at `2 / 3`, which only strong learners
reach; the threshold used here is the advantage that a weak learner guarantees, as in the proof of
[OliveiraSanthanam2017, Lemma 5]. On a random function, the output word of the learner has at most
`T n` bits whatever the oracle answers, so a union bound over these words and Hoeffding's
inequality for each of them bound the probability that any of them describes such a circuit, in the
manner of [OliveiraSanthanam2017, Lemma 4].

**Model.** The learner is a finite multi-tape fair-coin oracle machine. A request word `w` is
answered by the bit `f x`, where `x` is `w` read as `n` bits
(`Cslib.MachineLearning.UniformLearning.membershipOracle`), the input is `n` in unary, and the
output is the word `Cslib.Circuits.Boolean.gatesOutputWord` of a De Morgan circuit. The
distinguisher's time bound is `Cslib.Probability.IsOracleExpTimeOn`: one machine and one clock
`c 2 ^ (d n)`. Both definitions concern all large enough `n`.

This is a statement about distinguishers, not natural properties. A distinguisher need not decide
a language with bounded error, since on some truth tables it may accept with probability strictly
between `1 / 3` and `2 / 3`; the proceedings version of the source (LIPIcs 79, footnote 8,
p. 18:12) makes this point about `BPP`-natural properties.

## Main definitions

* `Cslib.MachineLearning.UniformLearning.membershipOracle`: membership queries as word requests.
* `Cslib.MachineLearning.UniformLearning.HasOracleLearner`: `(ε, δ)`-learners running in time `T`.
* `Cslib.MachineLearning.UniformLearning.HasNontrivialLearner`: non-trivial learners.
* `Cslib.MachineLearning.UniformLearning.IsComplexityDistinguisher`: complexity distinguishers.

## Main results

* `Cslib.MachineLearning.UniformLearning.HasOracleLearner.of_computesOracleInTimeOn`: an oracle
  program with an explicit halting time that learns is a learner.
* `Cslib.MachineLearning.UniformLearning.HasNontrivialLearner.exists_isComplexityDistinguisher`:
  non-trivial learners give complexity distinguishers running in time `2 ^ O(n)`.

## References

* [I. C. Oliveira, R. Santhanam, *Conspiracies between learning algorithms, circuit lower bounds,
  and pseudorandomness*][OliveiraSanthanam2017]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability Turing Turing.MultiTapeTM
open Filter Finset
open scoped BigOperators ENNReal

variable {n : ℕ}

/-- **Learners** [OliveiraSanthanam2017, Definition 1]. The class `C` has `(ε, δ)`-learners running
in time `T` when some finite multi-tape fair-coin oracle machine satisfies, for all large enough
`n`, on the input `n` in unary: against the membership oracle of every function `f` on `n` bits,
every run has halted after `T n` steps; and if `f ∈ C n`, then except with probability at most
`δ n` the output is the word `gatesOutputWord h` of a De Morgan circuit `h` whose error for `f`
under the uniform distribution is at most `ε n`. -/
@[expose] def HasOracleLearner (C : ∀ n, Set (BooleanFunction n)) (ε δ : ℕ → ℝ) (T : ℕ → ℕ) :
    Prop :=
  ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
    (machine : Turing.MultiTapePTM k Bool Control Unit), ∀ᶠ n in atTop,
    (∀ f : BooleanFunction n, ∀ final ∈ (ProbComp.eval ((machine.runOracleConfigFrom (T n)
        (machine.initialConfig (encUnary n))).run (membershipOracle f))).support,
      final.tapes.state = none) ∧
    ∀ f ∈ C n, (ProbComp.eval ((machine.runOracle (T n) (encUnary n)).run
        (membershipOracle f))).toOuterMeasure
      {w | ¬∃ h : Circuit signature n 1,
        w = gatesOutputWord h ∧ uniformError f (fun x => h.eval interpretation x 0) ≤ ε n} ≤
      ENNReal.ofReal (δ n)

/-- **Non-trivial learners** [OliveiraSanthanam2017, Definition 1]: `(1 / 2 - 1 / n ^ k, 1 / n)`
learners, for some fixed `k`, running in time `T n = 2 ^ n / n ^ ω(1)`. -/
@[expose] def HasNontrivialLearner (C : ∀ n, Set (BooleanFunction n)) : Prop :=
  ∃ (k : ℕ) (T : ℕ → ℕ), (∀ m, ∀ᶠ n in atTop, T n * n ^ m ≤ 2 ^ n) ∧
    HasOracleLearner C (fun n => 1 / 2 - 1 / (n : ℝ) ^ k) (fun n => 1 / (n : ℝ)) T

/-- **Complexity distinguishers** [OliveiraSanthanam2017, Definition 9]. For all large enough `n`,
the program `D n`, run against membership oracles, outputs `true` with probability at most `1 / 3`
on every member of `C n`, and with probability at least `2 / 3` on a uniformly random function on
`n` bits. Its running time is stated separately. -/
@[expose] def IsComplexityDistinguisher (C : ∀ n, Set (BooleanFunction n))
    (D : ℕ → FunctionOracleComp Unit Bool) : Prop :=
  ∀ᶠ n in atTop,
    (∀ g ∈ C n, (ProbComp.eval ((D n).run (membershipOracle g)) true).toReal ≤ 1 / 3) ∧
    2 / 3 ≤ 𝔼 g : BooleanFunction n, (ProbComp.eval ((D n).run (membershipOracle g)) true).toReal

/-- A membership oracle as a memoryless stateful oracle. -/
private theorem runWith_membershipOracle {β : Type} (f : BooleanFunction n)
    (program : FunctionOracleComp Unit β) :
    ProbOracleComp.runWith (fun q => StateT.lift (ProbComp.eval (membershipOracle f q)))
        program () =
      (ProbComp.eval (program.run (membershipOracle f))).map (·, ()) := by
  rw [ProbOracleComp.runWith_lift, ProbOracleComp.eval_run, OracleComp.evalWith_eq_interpret]

/-- Laws against a membership oracle are determined by the stateful runs. -/
private theorem eval_run_eq_of_runWith_eq {β : Type} (f : BooleanFunction n)
    {program program' : FunctionOracleComp Unit β}
    (h : ProbOracleComp.runWith (fun q => StateT.lift (ProbComp.eval (membershipOracle f q)))
        program () =
      ProbOracleComp.runWith (fun q => StateT.lift (ProbComp.eval (membershipOracle f q)))
        program' ()) :
    ProbComp.eval (program.run (membershipOracle f)) =
      ProbComp.eval (program'.run (membershipOracle f)) := by
  have hfst (p : PMF β) : (p.map (·, ())).map Prod.fst = p := by
    rw [PMF.map_comp]
    exact PMF.map_id p
  rw [runWith_membershipOracle, runWith_membershipOracle] at h
  rw [← hfst (ProbComp.eval (program.run (membershipOracle f))), h, hfst]

/-- **Oracle programs that halt in time `T` are learners.** If one finite machine realizes the
programs `learner n` and halts within `T n` steps against every stateful oracle, and these programs
learn `C` with error `ε` and confidence `1 - δ`, then `C` has `(ε, δ)`-learners running in time
`T`. The definition asks for halting against membership oracles only. -/
theorem HasOracleLearner.of_computesOracleInTimeOn {C : ∀ n, Set (BooleanFunction n)}
    {ε δ : ℕ → ℝ} {T : ℕ → ℕ} {learner : ℕ → FunctionOracleComp Unit (List Bool)}
    (htime : ComputesOracleInTimeOn encUnary encBits T learner)
    (hlearn : ∀ᶠ n in atTop, ∀ f ∈ C n,
      (ProbComp.eval ((learner n).run (membershipOracle f))).toOuterMeasure
        {w | ¬∃ h : Circuit signature n 1,
          w = gatesOutputWord h ∧ uniformError f (fun x => h.eval interpretation x 0) ≤ ε n} ≤
        ENNReal.ofReal (δ n)) :
    HasOracleLearner C ε δ T := by
  obtain ⟨-, k, Control, hfinite, machine, hmachine⟩ := htime
  refine ⟨k, Control, hfinite, machine, hlearn.mono fun n hn => ⟨fun f final hfinal => ?_,
    fun f hf => ?_⟩⟩
  · have h := (hmachine n Unit (fun q => StateT.lift (ProbComp.eval (membershipOracle f q))) ()).2
    rw [runWith_membershipOracle] at h
    exact h (final, ()) ((PMF.mem_support_map_iff _ _ _).2 ⟨final, hfinal, rfl⟩)
  · rw [← eval_run_eq_of_runWith_eq f
      (hmachine n Unit (fun q => StateT.lift (ProbComp.eval (membershipOracle f q))) ()).1]
    simpa only [coe_encBits, id_map] using hn f hf

/-! ### The distinguisher -/

/-- The value at `x` of the circuit that the word `w` describes. Every word describes one. -/
private def hypothesisValue (w : List Bool) (x : BitString n) : Bool :=
  evalOutput (List.ofFn x) (decGatesOutput.decode w).1 (decGatesOutput.decode w).2

/-- All points of the cube of dimension `n`, in truth-table order, when `size = 2 ^ n`. -/
private def points (n size : ℕ) : List (List Bool) := (List.range size).map (BitString.lowBits n)

/-- Whether to output `true`, from the dimension `size.1`, the number `size.2` of points, the
learner's output `w` and the oracle's replies: the circuit of `w` agrees with the replies on fewer
than a `1 / 2 + 1 / n ^ k` fraction of the points. -/
private def accepts (k : ℕ) (size : ℕ × ℕ) (w : List Bool) (replies : List (List Bool)) : Bool :=
  decide ((((points size.1 size.2).map fun x =>
      evalOutput x (decGatesOutput.decode w).1 (decGatesOutput.decode w).2).zipWith (· == ·)
        (replies.map fun r => r.headD false)).count true * (2 * size.1 ^ k) <
    size.2 * (size.1 ^ k + 2))

/-- Run the learner `machine` for `2 ^ n` steps, query every point and compare. -/
private noncomputable def distinguisher {j : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM j Bool Control Unit) (k n : ℕ) :
    FunctionOracleComp Unit Bool := do
  let w ← machine.runOracle (2 ^ n) (encUnary n)
  accepts k (n, 2 ^ n) w <$> (points n (2 ^ n)).mapM fun x =>
    List.take 1 <$> ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x)

/-- Padded instances: `n` and `2 ^ n`, both in unary. -/
private def encPadded : ℕ ↪ List Bool :=
  ⟨fun n => encProd encUnary encUnary (n, 2 ^ n),
    fun _ _ h => congrArg Prod.fst ((encProd encUnary encUnary).injective h)⟩

private theorem two_pow_le_length_encPadded (n : ℕ) : 2 ^ n ≤ (encPadded n).length := by
  enc_len [show encPadded n = encProd encUnary encUnary (n, 2 ^ n) from rfl]

private theorem computableInPolyTime_points :
    ComputableInPolyTime (fun q : ℕ × ℕ => points q.1 q.2) (encProd encUnary encUnary)
      (encList encBits) :=
  .mapWith (f := fun p : ℕ × ℕ => BitString.lowBits p.1 p.2)
    (.bitsLow (by polytime) (by polytime)) (by polytime)
    (ComputableInPolyTime.range_binary.comp (by polytime))

private theorem computableInPolyTime_accepts (k : ℕ) :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool × List (List Bool) => accepts k q.1 q.2.1 q.2.2)
      (encProd (encProd encUnary encUnary) (encProd encBits (encList encBits))) encBool := by
  let input := encProd (encProd encUnary encUnary) (encProd encBits (encList encBits))
  have _ := computableInPolyTime_points
  have _ := decGatesOutput.computableInPolyTime
  have _ : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool × List (List Bool)) × List Bool =>
        evalOutput p.2 (decGatesOutput.decode p.1.2.1).1 (decGatesOutput.decode p.1.2.1).2)
      (encProd input encBits) encBool :=
    computableInPolyTime_evalOutput (by polytime) (by polytime) (by polytime)
  have hvalues : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool × List (List Bool) =>
        (points q.1.1 q.1.2).map fun x =>
          evalOutput x (decGatesOutput.decode q.2.1).1 (decGatesOutput.decode q.2.1).2)
      input encBits := by polytime
  have hreplies : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool × List (List Bool) => q.2.2.map fun r => r.headD false)
      input encBits :=
    ComputableInPolyTime.mapToBitsWithInput (by polytime)
      (ComputableInPolyTime.listHeadDWithInput (fallback := fun _ => false)
        (ComputableInPolyTime.bitsToList.comp (by polytime)) (by polytime))
  have _ := ComputableInPolyTime.bitsZipWithInput (· == ·) hvalues hreplies
  polytime [accepts]

/-- On padded instances the learner, run for `2 ^ n` steps, is strict oracle PPT. -/
private theorem isOraclePPTOn_runOracle_two_pow {j : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM j Bool Control Unit) :
    IsOraclePPTOn encPadded encBits fun n => machine.runOracle (2 ^ n) (encUnary n) := by
  obtain ⟨C, hpow⟩ :=
    (ComputableInPolyTime.id' (encIn := encUnary)).exists_computableInO_unary_two_pow
  obtain ⟨c, hrun⟩ := exists_computesOracleInTimeOn_runOracle machine hpow
  have hn : ComputableInPolyTime (fun n => n) encPadded encUnary :=
    (ComputableInPolyTime.of_eq (f := fun n => (n, 2 ^ n)) (encIn := encPadded)
      (encOut := encProd encUnary encUnary) fun _ => rfl).fst'
  obtain ⟨t, s, ht, -, hn⟩ := hn.exists_bounds
  refine (ComputesOracleInTimeOn.preprocess hrun hn).isOraclePPTOn ?_
  simp only [encUnary_apply, List.length_replicate,
    show ∀ a : ℕ, (4 : ℕ) ^ a = 2 ^ a * 2 ^ a from fun a => mul_pow 2 2 a]
  growth_poly [two_pow_le_length_encPadded]

/-- The distinguisher runs in time `2 ^ O(n)`. -/
private theorem isOracleExpTimeOn_distinguisher {j : ℕ} {Control : Type} [Finite Control]
    (machine : Turing.MultiTapePTM j Bool Control Unit) (k : ℕ) :
    IsOracleExpTimeOn encUnary encBool (distinguisher machine k) := by
  have _ : ComputableInPolyTime (fun n => (n, 2 ^ n)) encPadded (encProd encUnary encUnary) :=
    .of_eq fun _ => rfl
  have _ := computableInPolyTime_points
  have _ := computableInPolyTime_accepts k
  have hpoints : ComputableInPolyTime (fun p : ℕ × List Bool => points p.1 (2 ^ p.1))
      (encProd encPadded encBits) (encList encBits) := by polytime
  have haccepts : ComputableInPolyTime
      (fun q : (ℕ × List Bool) × List (List Bool) => accepts k (q.1.1, 2 ^ q.1.1) q.1.2 q.2)
      (encProd (encProd encPadded encBits) (encList encBits)) encBool := by polytime
  have hquery := IsOraclePPTOn.mapM_query_take () hpoints (limit := fun _ => 1) (by polytime)
  have hprogram : IsOraclePPTOn encPadded encBool (distinguisher machine k) :=
    (isOraclePPTOn_runOracle_two_pow machine).bind_with (hquery.map_with haccepts)
  obtain ⟨d, S, hwrite⟩ := Cslib.Complexity.exists_computableInO_delimit_append_two_pow
    (enc := encUnary) (f := fun n => n) ComputableInPolyTime.id' fun _ => le_rfl
  refine hprogram.preprocess_exp (prepare := fun n => n) (d := d)
    (hwrite.of_enc_eq fun n => ?_)
  change encProd encUnary encUnary (n, 2 ^ n) = _
  simp [encProd_apply]

/-- Querying a list of points of `g` returns the values of `g` there. -/
private theorem run_mapM_query (g : BooleanFunction n) (xs : List (List Bool)) :
    ProbOracleComp.run (xs.mapM fun x => List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool) ((), x))
      (membershipOracle g) = pure (xs.map fun x => [g (BitString.ofList n x)]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, ih, membershipOracle]

/-- On the replies of `g` at all points, the distinguisher compares the number of points where the
circuit of `w` agrees with `g` against its threshold. -/
private theorem accepts_replies (k : ℕ) (g : BooleanFunction n) (w : List Bool) :
    accepts k (n, 2 ^ n) w ((points n (2 ^ n)).map fun x => [g (BitString.ofList n x)]) =
      decide (#{x : BitString n | hypothesisValue w x = g x} * (2 * n ^ k) <
        2 ^ n * (n ^ k + 2)) := by
  have hpoints : points n (2 ^ n) =
      (List.finRange (2 ^ n)).map fun i => List.ofFn ((BitString.equivFin n).symm i) := by
    rw [points, ← List.map_coe_finRange_eq_range, List.map_map]
    exact List.map_congr_left fun i _ => BitString.lowBits_eq_ofFn_equivFin_symm n i
  have hcount : (((points n (2 ^ n)).map fun x =>
      evalOutput x (decGatesOutput.decode w).1 (decGatesOutput.decode w).2).zipWith (· == ·)
        (((points n (2 ^ n)).map fun x => [g (BitString.ofList n x)]).map fun r =>
          r.headD false)).count true = #{x : BitString n | hypothesisValue w x = g x} := by
    rw [List.map_map, List.zipWith_map, List.zipWith_self, hpoints, List.map_map,
      List.count_eq_countP, List.countP_map]
    refine Eq.trans ?_ (card_equiv (BitString.equivFin n).symm (s := {i |
      hypothesisValue w ((BitString.equivFin n).symm i) = g ((BitString.equivFin n).symm i)})
      fun i => by simp)
    rw [card_def, filter_val, Fin.univ_def, Multiset.filter_coe, Multiset.coe_card,
      ← List.countP_eq_length_filter]
    refine List.countP_congr fun i _ => ?_
    simp only [hypothesisValue, Function.comp_apply, BitString.ofList_ofFn, beq_iff_eq]
    exact decide_eq_true_iff.symm
  rw [accepts, hcount]

/-- The law of the distinguisher against `g`. -/
private theorem eval_run_distinguisher {j : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM j Bool Control Unit) (k : ℕ) (g : BooleanFunction n) :
    ProbComp.eval ((distinguisher machine k n).run (membershipOracle g)) =
      (ProbComp.eval ((machine.runOracle (2 ^ n) (encUnary n)).run (membershipOracle g))).map
        fun w => decide (#{x : BitString n | hypothesisValue w x = g x} * (2 * n ^ k) <
          2 ^ n * (n ^ k + 2)) := by
  rw [← ProbComp.eval_map, distinguisher, ProbOracleComp.run_bind, map_eq_pure_bind]
  refine congrArg ProbComp.eval (congrArg _ (funext fun w => ?_))
  rw [ProbOracleComp.run_map, run_mapM_query]
  exact congrArg (fun b => (pure b : ProbComp Bool)) (accepts_replies k g w)

/-! ### Correctness -/

/-- Once the machine has halted against `g`, running it longer does not change the law of its
output. -/
private theorem eval_runOracle_eq_of_halted {j : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM j Bool Control Unit) (g : BooleanFunction n)
    (input : List Bool) {fuel larger : ℕ} (hle : fuel ≤ larger)
    (hhalt : ∀ final ∈ (ProbComp.eval ((machine.runOracleConfigFrom fuel
      (machine.initialConfig input)).run (membershipOracle g))).support,
      final.tapes.state = none) :
    ProbComp.eval ((machine.runOracle larger input).run (membershipOracle g)) =
      ProbComp.eval ((machine.runOracle fuel input).run (membershipOracle g)) := by
  have h := MultiTapePTM.run_interpret_runOracleConfigFrom_eq_of_halted machine
    (fun q => StateT.lift (ProbComp.eval (membershipOracle g q))) (machine.initialConfig input)
    hle () (by
      rw [runWith_membershipOracle]
      intro final hfinal
      obtain ⟨cfg, hcfg, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hfinal
      exact hhalt cfg hcfg)
  rw [MultiTapePTM.runOracle_eq_map, MultiTapePTM.runOracle_eq_map, ProbOracleComp.run_map,
    ProbOracleComp.run_map, ProbComp.eval_map, ProbComp.eval_map,
    eval_run_eq_of_runWith_eq g h]

/-- The output has at most as many bits as the machine runs steps, whatever the oracle answers. -/
private theorem length_le_of_mem_support_run {j : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM j Bool Control Unit) (g : BooleanFunction n)
    (fuel : ℕ) (input w : List Bool)
    (hw : w ∈ (ProbComp.eval ((machine.runOracle fuel input).run (membershipOracle g))).support) :
    w.length ≤ fuel :=
  machine.length_output_runOracle_le (fun q => StateT.lift (ProbComp.eval (membershipOracle g q)))
    fuel input w () () (by
      rw [runWith_membershipOracle]
      exact (PMF.mem_support_map_iff _ _ _).2 ⟨w, hw, rfl⟩)

/-- The threshold of the distinguisher, in real numbers. -/
private theorem threshold_iff {k a : ℕ} (hn : 0 < n) :
    a * (2 * n ^ k) < 2 ^ n * (n ^ k + 2) ↔ (a : ℝ) < 2 ^ n / 2 + 2 ^ n / (n : ℝ) ^ k := by
  have hnk : (0 : ℝ) < (n : ℝ) ^ k := by positivity
  have h : (2 : ℝ) ^ n / 2 + 2 ^ n / (n : ℝ) ^ k =
      2 ^ n * ((n : ℝ) ^ k + 2) / (2 * (n : ℝ) ^ k) := by field_simp
  rw [h, lt_div_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

/-- A word describing a circuit with error at most `1 / 2 - 1 / n ^ k` agrees with the target on at
least a `1 / 2 + 1 / n ^ k` fraction of the points. -/
private theorem le_card_agree_of_uniformError_le {k : ℕ} {g : BooleanFunction n}
    (h : Circuit signature n 1)
    (herr : uniformError g (fun x => h.eval interpretation x 0) ≤ 1 / 2 - 1 / (n : ℝ) ^ k) :
    (2 : ℝ) ^ n / 2 + 2 ^ n / (n : ℝ) ^ k ≤
      #{x : BitString n | hypothesisValue (gatesOutputWord h) x = g x} := by
  have hvalue : hypothesisValue (gatesOutputWord h) = fun x : BitString n =>
      h.eval interpretation x 0 := by
    funext x
    rw [hypothesisValue, decode_gatesOutputWord, Circuit.eval_eq_evalOutput]
  rw [uniformError_eq_one_sub_dens, nnratCast_dens, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at herr
  push_cast at herr
  have hpow : (0 : ℝ) < 2 ^ n := by positivity
  have := mul_le_mul_of_nonneg_right (show 1 / 2 + 1 / (n : ℝ) ^ k ≤
    (#{x : BitString n | h.eval interpretation x 0 = g x} : ℝ) / 2 ^ n by linarith) hpow.le
  rw [div_mul_cancel₀ _ hpow.ne'] at this
  rw [hvalue]
  exact (show _ = _ by ring).trans_le this

/-- Few functions agree well with a circuit described by a short word: a union bound over the words
of length at most `T`, after [OliveiraSanthanam2017, Lemma 4]. -/
private theorem card_filter_exists_agree_le (T : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (H : List Bool → BooleanFunction n) :
    (#{g : BooleanFunction n | ∃ w ∈ BitString.shortWords T,
        (2 : ℝ) ^ n / 2 + t ≤ #{x | H w x = g x}} : ℝ) ≤
      2 ^ (T + 1) * (2 ^ 2 ^ n * Real.exp (-(2 * t ^ 2 / 2 ^ n))) := by
  classical
  have hunion : #{g : BooleanFunction n | ∃ w ∈ BitString.shortWords T,
        (2 : ℝ) ^ n / 2 + t ≤ #{x | H w x = g x}} ≤
      ∑ w ∈ BitString.shortWords T,
        #{g : BooleanFunction n | (2 : ℝ) ^ n / 2 + t ≤ #{x | H w x = g x}} := by
    refine (card_le_card fun g hg => ?_).trans card_biUnion_le
    simpa using hg
  calc _ ≤ ∑ w ∈ BitString.shortWords T,
        (#{g : BooleanFunction n | (2 : ℝ) ^ n / 2 + t ≤ #{x | H w x = g x}} : ℝ) := by
        exact_mod_cast hunion
    _ ≤ ∑ _w ∈ BitString.shortWords T, 2 ^ 2 ^ n * Real.exp (-(2 * t ^ 2 / 2 ^ n)) :=
        sum_le_sum fun w _ => by
          simpa only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            Nat.cast_pow, Nat.cast_ofNat] using BitString.card_filter_add_le_card_agree_le (H w) ht
    _ ≤ 2 ^ (T + 1) * (2 ^ 2 ^ n * Real.exp (-(2 * t ^ 2 / 2 ^ n))) := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast (BitString.card_shortWords_lt T).le

/-- **A random function agrees well with no short description.** If `T n ^ (2 k) ≤ 2 ^ n` and
`3 n ^ (2 k) ≤ 2 ^ n`, then at most a third of the functions on `n` bits agree on at least a
`1 / 2 + 1 / n ^ k` fraction of the points with the circuit of some word of length at most `T`. -/
private theorem dens_filter_exists_agree_le {T k : ℕ} (hn : 0 < n) (hT : T * n ^ (2 * k) ≤ 2 ^ n)
    (h3 : 3 * n ^ (2 * k) ≤ 2 ^ n) :
    (dens {g : BooleanFunction n | ∃ w ∈ BitString.shortWords T,
      (2 : ℝ) ^ n / 2 + 2 ^ n / (n : ℝ) ^ k ≤ #{x | hypothesisValue w x = g x}} : ℝ) ≤ 1 / 3 := by
  set X : ℝ := 2 ^ n / (n : ℝ) ^ (2 * k) with hX
  have hX3 : 3 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    exact_mod_cast h3
  have hTX : (T : ℝ) ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    exact_mod_cast hT
  -- the union bound over `2 ^ (T + 1)` words is at most `1 / 3`
  have hsmall : (2 : ℝ) ^ (T + 1) * Real.exp (-(2 * X)) ≤ 1 / 3 := by
    calc (2 : ℝ) ^ (T + 1) * Real.exp (-(2 * X))
        ≤ Real.exp 1 ^ (T + 1) * Real.exp (-(2 * X)) := by
          gcongr
          linarith [Real.add_one_le_exp 1]
      _ = Real.exp ((T + 1 : ℕ) + -(2 * X)) := by
          rw [← Real.exp_natCast_mul, mul_one, ← Real.exp_add]
      _ ≤ Real.exp (-2) := Real.exp_le_exp.2 (by push_cast; linarith)
      _ ≤ 1 / 3 := by
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 2])
  have hexp : 2 * ((2 : ℝ) ^ n / (n : ℝ) ^ k) ^ 2 / 2 ^ n = 2 * X := by
    rw [hX, mul_comm 2 k, pow_mul]
    field_simp
  have h := card_filter_exists_agree_le T (t := 2 ^ n / (n : ℝ) ^ k) (by positivity)
    (hypothesisValue (n := n))
  rw [hexp, mul_left_comm] at h
  rw [nnratCast_dens, show Fintype.card (BooleanFunction n) = 2 ^ 2 ^ n by simp,
    div_le_iff₀ (by positivity), mul_comm (1 / 3 : ℝ)]
  push_cast
  exact h.trans (by gcongr)

/-- Against `g`, the distinguisher outputs `true` exactly when the circuit of the learner's output
agrees with `g` on fewer than a `1 / 2 + 1 / n ^ k` fraction of the points, provided the learner
has halted after `T ≤ 2 ^ n` steps. -/
private theorem eval_run_distinguisher_true {j : ℕ} {Control : Type}
    (machine : Turing.MultiTapePTM j Bool Control Unit) (k : ℕ) (g : BooleanFunction n) {T : ℕ}
    (hn : 0 < n) (hT : T ≤ 2 ^ n)
    (hhalt : ∀ final ∈ (ProbComp.eval ((machine.runOracleConfigFrom T
      (machine.initialConfig (encUnary n))).run (membershipOracle g))).support,
      final.tapes.state = none) :
    ProbComp.eval ((distinguisher machine k n).run (membershipOracle g)) true =
      (ProbComp.eval ((machine.runOracle T (encUnary n)).run (membershipOracle g))).toOuterMeasure
        {w | (#{x : BitString n | hypothesisValue w x = g x} : ℝ) <
          2 ^ n / 2 + 2 ^ n / (n : ℝ) ^ k} := by
  rw [eval_run_distinguisher, eval_runOracle_eq_of_halted machine g (encUnary n) hT hhalt,
    Probability.PMF.map_decide_apply_true]
  simp only [threshold_iff hn]

/-- **Non-trivial learners give complexity distinguishers** [OliveiraSanthanam2017, Theorem 8,
(1) ⇒ (5)]. If `C` has non-trivial learners, then it has a complexity distinguisher running in time
`2 ^ O(n)`: some program `D`, realized by one oracle machine under a clock `c 2 ^ (d n)` on the
input `n` in unary, outputs `true` with probability at most `1 / 3` on every member of `C n` and
with probability at least `2 / 3` on a uniformly random function, for all large enough `n`. -/
theorem HasNontrivialLearner.exists_isComplexityDistinguisher
    {C : ∀ n, Set (BooleanFunction n)} (hC : HasNontrivialLearner C) :
    ∃ D : ℕ → FunctionOracleComp Unit Bool,
      IsOracleExpTimeOn encUnary encBool D ∧ IsComplexityDistinguisher C D := by
  classical
  obtain ⟨k, T, hT, j, Control, _, machine, hlearn⟩ := hC
  refine ⟨distinguisher machine k, isOracleExpTimeOn_distinguisher machine k, ?_⟩
  have hbig : ∀ᶠ n in atTop, 3 * n ^ (2 * k) < 2 ^ n :=
    (show PolynomiallyBounded fun n => 3 * n ^ (2 * k) by fun_prop).eventually_lt_two_pow
  filter_upwards [hlearn, hT 0, hT (2 * k), hbig, eventually_ge_atTop 3] with n hn hT0 hTk h3 hn3
  rw [pow_zero, mul_one] at hT0
  have haccept (g : BooleanFunction n) :=
    eval_run_distinguisher_true machine k g (by omega) hT0 (hn.1 g)
  refine ⟨fun g hg => ?_, ?_⟩
  · -- on the class, outputting `true` means that the learner failed
    rw [haccept]
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) ((PMF.toOuterMeasure _).mono
      (fun w hw => ?_) |>.trans ((hn.2 g hg).trans (ENNReal.ofReal_le_ofReal ?_)))
    · rintro ⟨h, rfl, herr⟩
      exact (le_card_agree_of_uniformError_le h herr).not_gt hw
    · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn3)
  · -- a random function rarely agrees well with any possible output
    have hbad := dens_filter_exists_agree_le (by omega) hTk h3.le
    set bad : Finset (BooleanFunction n) := {g | ∃ w ∈ BitString.shortWords (T n),
      (2 : ℝ) ^ n / 2 + 2 ^ n / (n : ℝ) ^ k ≤ #{x | hypothesisValue w x = g x}}
    have hpoint (g : BooleanFunction n) : 1 - (if g ∈ bad then 1 else 0) ≤
        (ProbComp.eval ((distinguisher machine k n).run (membershipOracle g)) true).toReal := by
      split_ifs with hg
      · simp
      rw [haccept, (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun w hw => ?_, sub_zero,
        ENNReal.toReal_one]
      refine lt_of_not_ge fun h => hg (mem_filter.2 ⟨mem_univ _, w, ?_, h⟩)
      exact BitString.mem_shortWords.2 (length_le_of_mem_support_run machine g _ _ _ hw)
    calc (2 / 3 : ℝ) ≤ 1 - bad.dens := by linarith
      _ = 𝔼 g : BooleanFunction n, (1 - if g ∈ bad then 1 else 0) := by
          rw [expect_sub_distrib, Fintype.expect_const, Fintype.expect_boole_mem]
      _ ≤ _ := expect_le_expect fun g _ => hpoint g

end Cslib.MachineLearning.UniformLearning
