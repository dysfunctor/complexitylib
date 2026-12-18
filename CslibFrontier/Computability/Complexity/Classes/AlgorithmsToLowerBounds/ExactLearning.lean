/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Languages.Slice
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Computability.Circuit.Encoding.Check
import CslibFrontier.Computability.Circuit.Encoding.Layer
import CslibFrontier.Computability.Circuit.Encoding.PartialDecoder
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Linarith
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime

/-!
# Exact learning (`MQ + EQ`) yields almost-everywhere deterministic lower bounds

This module formalizes deterministic exact-learning-to-lower-bound diagonalization on native
multi-tape Turing machines, after [KlivansKothariOliveira2013] and [FortnowKlivans2009]
(primary-source locators not yet checked; multi-tape simulation incurs polynomial overhead
`(n + T n + 1) ^ D` in `T`):

* **General `T`-parametric bound (`exists_mem_DTIME_poly_ae_notMem_of_exactLearnable`)**: if a
  slice concept class `C_slice : ∀ n, Set (BooleanFunction n)` admits a deterministic improper
  `MQ + EQ` exact learner running in time `T` with `∀ᶠ n, T n + 1 ≤ 2 ^ n`, where
  `fun x : List Bool => T x.length` is computable from `encBits` to `encUnary` within time
  `tT x.length` and space `sT x.length`, then for some constant `D : ℕ` there exists a language
  `L ∈ DTIME encBits (fun n => tT n + (n + T n + 1) ^ D)` with `∀ᶠ n, L.slice n ∉ C_slice n`.
* **Polynomial corollary (`exists_mem_P_ae_notMem_of_exactLearnable_poly`)**: polynomial-time
  exact learning yields an almost-everywhere lower bound in `P`.
* **Subexponential corollary (`exists_mem_DTIME_subexp_ae_notMem_of_exactLearnable`)**: exact
  learning in time `2 ^ Nat.nthRoot r n` (`r ≥ 2`) yields an almost-everywhere lower bound in
  `DTIME (2 ^ Nat.nthRoot (r - 1) n) ∩ E`.

The proof runs the learner on `encUnary n` against a deterministic adversarial oracle that keeps a
chronological table `M : List (List Bool × Bool)` of committed `(input, value)` pairs:

* On an `MQ` query `q` of length `n`, return `M.lookup q` if present, else commit `(q, false)` at
  the end of `M` and return `[false]`.
* On an `EQ` query encoding a valid `n`-input De Morgan circuit `H`, search `M` in chronological
  order for a committed counterexample; if `H` agrees with all of `M`, find the first index
  `i ≤ M.length` whose `n`-bit string `lowBits n i` is absent from `M`, commit
  `(lowBits n i, !H(lowBits n i))` at the end of `M`, and return `true :: lowBits n i`.
* After `T n` steps, if the learner's output encodes a valid `n`-input circuit `H_final` agreeing
  with all of `M`, commit one final fresh counterexample defeating `H_final`.

Because `M` grows strictly by appending fresh keys and `EQ` searches `M` chronologically, every
step of the adversarial simulation agrees identically with a fixed stateless `ValidExactOracle`
for the resulting truth function `f_n`, while the final commit guarantees `H_final` fails on `f_n`.

## Main definitions

* `Cslib.Complexity.ExactQueryOp`: the two oracle channels (`mq`, `eq`) of Angluin's model.
* `Cslib.Complexity.ValidExactOracle`: stateless soundness contract for `(MQ, EQ)` oracles.
* `Cslib.Complexity.ExactLearnableInDTIME`: deterministic improper `MQ + EQ` learnability on native
  `MultiTapePTM` machines.

## Main results

* `Cslib.Complexity.exists_mem_DTIME_poly_ae_notMem_of_exactLearnable`: general `T`-parametric
  multi-tape `DTIME(poly(T))` diagonalization from exact learning.
* `Cslib.Complexity.exists_mem_P_ae_notMem_of_exactLearnable_poly`: polynomial-time exact learning
  implies an almost-everywhere lower bound in `P`.
* `Cslib.Complexity.exists_mem_DTIME_subexp_ae_notMem_of_exactLearnable`: subexponential
  deterministic `MQ + EQ` learning (`2 ^ Nat.nthRoot r n`, `r ≥ 2`) implies an almost-everywhere
  circuit lower bound in `DTIME (2 ^ Nat.nthRoot (r - 1) n) ⊆ E`.

## References

* [D. Angluin, *Queries and concept learning*][Angluin1988]
* [L. Fortnow, A. R. Klivans, *Efficient learning algorithms yield circuit lower bounds*]
  [FortnowKlivans2009]
* [A. R. Klivans, P. Kothari, I. C. Oliveira, *Constructing hard functions from learning
  algorithms*][KlivansKothariOliveira2013]
-/

public section

namespace Cslib.Complexity

open Filter Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
  _root_.Turing.MultiTapePTM

/-! ### Exact `MQ + EQ` oracle model -/

/-- The two oracle channels of Angluin's exact learning model: membership queries (`mq`) and
equivalence queries (`eq`) [Angluin1988]. -/
inductive ExactQueryOp : Type
  | mq
  | eq
  deriving DecidableEq

instance : Fintype ExactQueryOp where
  elems := {.mq, .eq}
  complete := fun x => by cases x <;> simp

/-- Stateless soundness specification of an `(MQ, EQ)` oracle for a target Boolean function
`f : BooleanFunction n`:
* `MQ(q)` returns `[f (ofList n q)]` when `|q| = n`, and `[false]` otherwise.
* `EQ(encCircuit 1 ⟨n, H⟩)` returns `[false]` when `H` computes `f`, and `true :: List.ofFn z`
  for some counterexample `z` with `H(z) ≠ f z` otherwise.
* Malformed `EQ` requests return `[false]`. -/
@[expose] def ValidExactOracle (n : ℕ) (f : BooleanFunction n)
    (ans : ExactQueryOp × List Bool → List Bool) : Prop :=
  (∀ q : List Bool,
    ans (.mq, q) = if q.length = n then [f (BitString.ofList n q)] else [false]) ∧
  (∀ H : Circuit signature n 1,
    (∀ x : BitString n, H.eval interpretation x 0 = f x) →
      ans (.eq, encCircuit 1 ⟨n, H⟩) = [false]) ∧
  (∀ H : Circuit signature n 1,
    (∃ x : BitString n, H.eval interpretation x 0 ≠ f x) →
      ∃ z : BitString n, ans (.eq, encCircuit 1 ⟨n, H⟩) = true :: List.ofFn z ∧
        H.eval interpretation z 0 ≠ f z) ∧
  (∀ w : List Bool, (∀ H : Circuit signature n 1, w ≠ encCircuit 1 ⟨n, H⟩) →
    ans (.eq, w) = [false])

/-- **Deterministic improper `MQ + EQ` exact learnability in time `T`:** a single finite-state
deterministic oracle `MultiTapePTM` (coins fixed to `false`) with `ExactQueryOp` channels whose
output tape after `T n` steps against every `ValidExactOracle n f` equals an encoded De Morgan
circuit `encCircuit 1 ⟨n, H⟩` computing `f`, for every `f ∈ C_slice n` and all sufficiently large
`n`. (No explicit `.state = none` halting guard is required on the `T n`-step configuration, which
keeps the learning hypothesis strictly more general.) -/
@[expose] def ExactLearnableInDTIME (C_slice : ∀ n, Set (BooleanFunction n)) (T : ℕ → ℕ) : Prop :=
  ∃ (k : ℕ) (State : Type) (_ : Finite State)
    (machine : MultiTapePTM k Bool State ExactQueryOp),
    ∀ᶠ n : ℕ in atTop, ∀ f ∈ C_slice n, ∀ ans : ExactQueryOp × List Bool → List Bool,
      ValidExactOracle n f ans →
      ∃ H : Circuit signature n 1,
        OracleComp.interpret (m := Id) ans
          (machine.run (pure false) (fun op w => OracleComp.query (op, w)) (T n) (encUnary n)) =
          encCircuit 1 ⟨n, H⟩ ∧
        H.Computes interpretation (single f)

/-! ### Non-vacuity witness for `ExactLearnableInDTIME` -/

/-- One-gate constant De Morgan circuit computing `fun _ => b` on `n` inputs. -/
private def constBoolCircuit (n : ℕ) (b : Bool) : Circuit signature n 1 where
  program := .gate .empty ⟨.const b, Fin.elim0⟩
  outputs := fun _ => .gate 0

/-- Admitted-class non-vacuity witness: the non-trivial two-function concept class of constant
Boolean functions `{fun _ => false, fun _ => true}` is exact-learnable via a single `MQ` query on
`encUnary n` within `2 ^ Nat.nthRoot r n` steps for every `r ≥ 1` (in particular `r = 2`,
discharging the learnability hypothesis of `exists_mem_DTIME_subexp_ae_notMem_of_exactLearnable`
and `exists_mem_DTIME_poly_ae_notMem_of_exactLearnable`). -/
private example {r : ℕ} (hr : 1 ≤ r) :
    ExactLearnableInDTIME (fun _ => {fun _ => false, fun _ => true})
      (fun n => 2 ^ Nat.nthRoot r n) := by
  let encConstCode : ℕ × List Bool → List Bool := fun p =>
    encProd encUnary Boolean.encCode (p.1, ([(.const (p.2.headD false), [])], [p.1]))
  have hencConst : ComputableInPolyTime encConstCode (encProd encUnary encBits) encBits := by
    have _ : ComputableInPolyTime (Boolean.Op.const) encBool Boolean.encOp := .of_finite _
    have hpair : ComputableInPolyTime
        (fun p : ℕ × List Bool => (p.1, ([(.const (p.2.headD false), [])], [p.1])))
        (encProd encUnary encBits) (encProd encUnary Boolean.encCode) := by realize_ppt
    exact hpair.encoding_comp
  let prog : ℕ → WordQueryComp ExactQueryOp (List Bool) := fun n => do
    let ans ← List.take 1 <$> OracleComp.query (.mq, encUnary n)
    pure (encConstCode (n, ans))
  have hcert : Probability.IsOraclePPTOn encUnary encBits
      (fun n => OracleComp.interpret ProbOracleComp.query (prog n)) := by
    have hprog : Probability.IsOraclePPTOn encUnary encBits
        (fun n => do
          let ans ← List.take 1 <$> ProbOracleComp.query (ExactQueryOp.mq, encUnary n)
          pure (encConstCode (n, ans))) := by
      have _ : ComputableInPolyTime (fun n : ℕ => encUnary n) encUnary encBits :=
        ComputableInPolyTime.id'.encoding_comp
      realize_ppt
    simpa only [prog, OracleComp.interpret_bind, OracleComp.interpret_map,
      OracleComp.interpret_query, OracleComp.interpret_pure] using hprog
  obtain ⟨-, k, Control, hfin, machine, c, d, htidy⟩ := hcert.oraclePhase
  let T : ℕ → ℕ := fun n => max (c * (n + 1) ^ d) (2 ^ Nat.nthRoot r n)
  obtain ⟨m, finMachine, hrun⟩ :=
    Probability.IsOraclePPTOn.exists_fin_run_pure_false_of_clock
      (input := encUnary) (output := encBits) (program := prog) (T := T) machine
      fun n _ oracle s => by
        have hle : c * ((encUnary n).length + 1) ^ d ≤ T n := by
          simpa only [T, encUnary_apply, List.length_replicate] using
            le_max_left (c * (n + 1) ^ d) (2 ^ Nat.nthRoot r n)
        exact (((htidy n).mono hle).runOracle oracle s).symm
  refine ⟨k, Fin m, inferInstance, finMachine, ?_⟩
  filter_upwards [Nat.eventually_mul_pow_le_two_pow_nthRoot (by omega : 0 < r) c d]
    with n hn f hf ans hans
  have hmq : ans (.mq, encUnary n) = [f (BitString.ofList n (encUnary n))] := by
    simpa only [encUnary_apply, List.length_replicate, ↓reduceIte] using hans.1 (encUnary n)
  refine ⟨constBoolCircuit n (f (BitString.ofList n (encUnary n))), ?_, ?_⟩
  · have hr' := hrun n ans
    rw [show T n = 2 ^ Nat.nthRoot r n from max_eq_right hn] at hr'
    simp only [prog, OracleComp.interpret_bind, OracleComp.interpret_map,
      OracleComp.interpret_query, OracleComp.interpret_pure, encBits_apply] at hr'
    change _ = encConstCode (n, List.take 1 (ans (.mq, encUnary n))) at hr'
    rw [hmq] at hr'
    simpa only [encConstCode, encCircuit_apply, constBoolCircuit, Circuit.code, Program.code,
      Line.code, List.nil_append, Wire.toNat, Wire.equivFin_gate, Fin.val_natAdd, Fin.val_zero,
      Nat.add_zero, List.ofFn_succ, List.ofFn_zero, Fin.isValue, List.take_succ_cons,
      List.take_zero, List.headD_cons] using hr'
  · rw [Circuit.computes_single_iff]
    intro x
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rcases hf with rfl | rfl <;>
      simp only [constBoolCircuit, Circuit.eval, Function.comp_apply, h0, Program.trace_gate_last,
        interpretation]

/-! ### Strict partial decoder for De Morgan circuit codes -/

section BoolCircuitDecoder

open ComputableInPolyTime

attribute [local irreducible] encNat encUnary

/-- Polynomial-time partial decoder for `encProd encUnary Boolean.encCode`. -/
private def partialDecoderBoolPair :
    PartialDecoder (encProd encUnary Boolean.encCode) :=
  PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.unary) Boolean.partialDecoderCode

/-- Strict polynomial-time validator and decoder for `n`-input 1-output De Morgan circuits:
returns `some H.code` iff `w = encCircuit 1 ⟨n, H⟩` for some `H : Circuit signature n 1`. -/
private def decodeValidBoolCircuit (n : ℕ) (w : List Bool) :
    Option (List (Boolean.Op × List ℕ) × List ℕ) :=
  (partialDecoderBoolPair.decode w).elim none fun q =>
    if decide (q.1 = n) && codeCheck signature q.1 q.2.1 &&
        decide (q.2.2.length = 1) && q.2.2.all (· < q.1 + q.2.1.length) then
      some q.2
    else none

private theorem decodeValidBoolCircuit_encCircuit {n : ℕ} (H : Circuit signature n 1) :
    decodeValidBoolCircuit n (encCircuit 1 ⟨n, H⟩) = some H.code := by
  unfold decodeValidBoolCircuit
  rw [encCircuit_apply, partialDecoderBoolPair.decode_enc]
  have hcc : codeCheck signature n H.code.1 = true :=
    codeCheck_eq_true_iff.mpr H.isCodeFrom_code
  have hlen : H.code.2.length = 1 := by simp [Circuit.code]
  have hall : H.code.2.all (· < n + H.code.1.length) = true := by
    rw [List.all_eq_true]
    intro o ho
    simp only [Circuit.code, List.mem_ofFn] at ho
    obtain ⟨j, rfl⟩ := ho
    rw [Circuit.length_code_fst, decide_eq_true_eq]
    exact (H.outputs j).toNat_lt
  simp only [Option.elim_some, decide_true, hcc, hlen, hall, Bool.and_self, ↓reduceIte]

private theorem exists_circuit_of_decodeValidBoolCircuit_eq_some {n : ℕ} {w : List Bool}
    {code : List (Boolean.Op × List ℕ) × List ℕ}
    (h : decodeValidBoolCircuit n w = some code) :
    ∃ H : Circuit signature n 1, w = encCircuit 1 ⟨n, H⟩ ∧ H.code = code := by
  unfold decodeValidBoolCircuit at h
  cases hdec : partialDecoderBoolPair.decode w with
  | none => simp only [hdec, Option.elim_none, reduceCtorEq] at h
  | some p =>
    rcases p with ⟨m, gates, outs⟩
    simp only [hdec, Option.elim_some] at h
    split_ifs at h with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨rfl, hcc⟩, hlen⟩, hall⟩ := hcond
      obtain rfl : (gates, outs) = code := Option.some.inj h
      have hw : w = encProd encUnary Boolean.encCode (m, (gates, outs)) :=
        ((partialDecoderBoolPair.decode_eq_some_iff w (m, (gates, outs))).mp hdec).symm
      have hsome : (Circuit.ofCode (σ := signature) m 1 (gates, outs)).isSome := by
        refine Circuit.isSome_ofCode_iff.mpr ⟨codeCheck_eq_true_iff.mp hcc, hlen, ?_⟩
        intro o ho
        exact decide_eq_true_iff.mp ((List.all_eq_true.mp hall) o ho)
      refine ⟨(Circuit.ofCode (σ := signature) m 1 (gates, outs)).get hsome, ?_, ?_⟩
      · rw [encCircuit_apply, Circuit.code_of_ofCode_eq_some (Option.some_get hsome).symm]
        exact hw
      · exact Circuit.code_of_ofCode_eq_some (Option.some_get hsome).symm

private theorem decodeValidBoolCircuit_eq_none_of_not_enc {n : ℕ} {w : List Bool}
    (h : ∀ H : Circuit signature n 1, w ≠ encCircuit 1 ⟨n, H⟩) :
    decodeValidBoolCircuit n w = none := by
  cases hdec : decodeValidBoolCircuit n w with
  | none => rfl
  | some code =>
    obtain ⟨H, hw, -⟩ := exists_circuit_of_decodeValidBoolCircuit_eq_some hdec
    exact absurd hw (h H)

private theorem computableInPolyTime_decodeValidBoolCircuit :
    ComputableInPolyTime (fun p : ℕ × List Bool => decodeValidBoolCircuit p.1 p.2)
      (encProd encUnary encBits) (encOption Boolean.encCode) := by
  let eP := encProd encUnary Boolean.encCode
  have harity : ComputableInPolyTime signature.Arity Boolean.encOp encNat := .of_finite _
  have hcc : ComputableInPolyTime
      (fun u : (ℕ × List Bool) × (ℕ × (List (Boolean.Op × List ℕ) × List ℕ)) =>
        codeCheck signature u.2.1 u.2.2.1)
      (encProd (encProd encUnary encBits) eP) encBool :=
    Circuits.computableInPolyTime_codeCheck harity (by realize_ppt) (by realize_ppt)
  have _ : ComputableInPolyTime partialDecoderBoolPair.decode encBits (encOption eP) :=
    partialDecoderBoolPair.computable
  realize_ppt [decodeValidBoolCircuit]

end BoolCircuitDecoder

/-! ### Adversarial `MQ + EQ` simulator -/

/-- Evaluate the single output wire of a decoded De Morgan circuit code on bitstring `z`. -/
private def evalCodeBit (code : List (Boolean.Op × List ℕ) × List ℕ) (z : List Bool) : Bool :=
  Boolean.evalOutput z code.1 (code.2.getD 0 0)

private theorem evalCodeBit_circuit {n : ℕ} (H : Circuit signature n 1) (x : BitString n) :
    evalCodeBit H.code (List.ofFn x) = H.eval interpretation x 0 := by
  rw [evalCodeBit, Circuit.eval_eq_evalOutput]
  simp [Circuit.code]

/-- Find the first `i ≤ M.length` whose `n`-bit string `lowBits n i` is absent from `M`. -/
private def findFresh (n : ℕ) (M : List (List Bool × Bool)) : List Bool :=
  match (List.range (M.length + 1)).find?
      (fun i => !M.any fun p => decide (p.1 = BitString.lowBits n i)) with
  | some i => BitString.lowBits n i
  | none => List.replicate n false

private theorem length_findFresh (n : ℕ) (M : List (List Bool × Bool)) :
    (findFresh n M).length = n := by
  unfold findFresh
  split
  · exact BitString.length_lowBits n _
  · exact List.length_replicate

private theorem findFresh_not_mem {n : ℕ} {M : List (List Bool × Bool)} (hM : M.length < 2 ^ n) :
    ∀ p ∈ M, p.1 ≠ findFresh n M := by
  have hex : ∃ i ∈ List.range (M.length + 1),
      (!M.any fun p => decide (p.1 = BitString.lowBits n i)) = true := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.range (M.length + 1)).image (BitString.lowBits n) ⊆
        (M.map Prod.fst).toFinset := by
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      have hi' : i ∈ List.range (M.length + 1) := List.mem_range.mpr (Finset.mem_range.mp hi)
      have hne : (!M.any fun p => decide (p.1 = BitString.lowBits n i)) = false :=
        Bool.eq_false_iff.mpr (hall i hi')
      simp only [Bool.not_eq_false', List.any_eq_true, decide_eq_true_eq] at hne
      obtain ⟨p, hp, hpeq⟩ := hne
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, hpeq⟩)
    have hinj : Set.InjOn (BitString.lowBits n) (Finset.range (M.length + 1) : Set ℕ) := by
      intro a ha b hb hab
      have ha' : a < 2 ^ n := lt_of_lt_of_le (Finset.mem_range.mp ha) hM
      have hb' : b < 2 ^ n := lt_of_lt_of_le (Finset.mem_range.mp hb) hM
      exact BitString.lowBits_injective_of_lt ha' hb' hab
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
    have hle : (M.map Prod.fst).toFinset.card ≤ M.length :=
      (List.toFinset_card_le _).trans (by simp)
    omega
  unfold findFresh
  cases hfind : (List.range (M.length + 1)).find?
      (fun i => !M.any fun p => decide (p.1 = BitString.lowBits n i)) with
  | none =>
    obtain ⟨i, hi, htrue⟩ := hex
    exact absurd ((List.find?_eq_none.mp hfind) i hi) (by simp [htrue])
  | some i =>
    have htrue := List.find?_some hfind
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq] at htrue
    intro p hp
    exact htrue p hp

private theorem key_len_append_singleton {M : List (List Bool × Bool)} {z : List Bool} {b : Bool}
    {n : ℕ} (hM : ∀ p ∈ M, p.1.length = n) (hz : z.length = n) :
    ∀ p ∈ M ++ [(z, b)], p.1.length = n := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hM p hp
  · exact (List.mem_singleton.mp hp) ▸ hz

/-- Branch dispatch for one step of the adversarial `(MQ, EQ)` simulator given `pendingQuery`. -/
private def advStepBranch {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State ExactQueryOp)
    (pq : Option (ExactQueryOp × State)) (n : ℕ)
    (st : FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) :
    FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool) :=
  match pq with
  | none => (machine.localStep st.1, st.2)
  | some (.mq, next) =>
    let q := (st.1.channels .mq).1
    if q.length = n then
      match st.2.lookup q with
      | some b => (st.1.receive .mq next [b], st.2)
      | none => (st.1.receive .mq next [false], st.2 ++ [(q, false)])
    else
      (st.1.receive .mq next [false], st.2)
  | some (.eq, next) =>
    let w := (st.1.channels .eq).1
    match decodeValidBoolCircuit n w with
    | none => (st.1.receive .eq next [false], st.2)
    | some code =>
      match st.2.find? fun p => evalCodeBit code p.1 != p.2 with
      | some p => (st.1.receive .eq next (true :: p.1), st.2)
      | none =>
        let z := findFresh n st.2
        (st.1.receive .eq next (true :: z), st.2 ++ [(z, !evalCodeBit code z)])

/-- One step of the adversarial `(MQ, EQ)` simulator on `(cfg, M)`. -/
private def advStep {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State ExactQueryOp) (n : ℕ)
    (st : FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) :
    FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool) :=
  advStepBranch machine (machine.pendingQuery st.1) n st

/-- Final commitment defeating the learner's output hypothesis if it still agrees with `M`. -/
private def advFinalize (n : ℕ) (out : List Bool) (M : List (List Bool × Bool)) :
    List (List Bool × Bool) :=
  match decodeValidBoolCircuit n out with
  | none => M
  | some code =>
    match M.find? fun p => evalCodeBit code p.1 != p.2 with
    | some _ => M
    | none =>
      let z := findFresh n M
      M ++ [(z, !evalCodeBit code z)]

/-- Unconditional storage invariant maintained by `advStep`: configuration `SpaceBound`,
`M.length ≤ steps`, and every key in `M` has length `n`. -/
private structure AdvSpaceInv {k : ℕ} {State : Type} (n steps : ℕ)
    (st : FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) : Prop where
  space : FiniteConfig.SpaceBound n steps (n + 1) st.1
  len_le : st.2.length ≤ steps
  key_len : ∀ p ∈ st.2, p.1.length = n

private theorem nodup_append_fresh {M : List (List Bool × Bool)} {z : List Bool} {b : Bool}
    (hnd : (M.map Prod.fst).Nodup) (hfresh : ∀ p ∈ M, p.1 ≠ z) :
    ((M ++ [(z, b)]).map Prod.fst).Nodup := by
  rw [List.map_append, List.map_singleton, List.nodup_append]
  refine ⟨hnd, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
  exact hfresh p hp (heq.trans (List.mem_singleton.mp hb))

private theorem advStep_noop_inv {k : ℕ} {State : Type} {n steps : ℕ}
    {st : FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)}
    {cfg' : FiniteConfig k Bool State ExactQueryOp}
    (h : AdvSpaceInv n steps st) (hcfg' : FiniteConfig.SpaceBound n (steps + 1) (n + 1) cfg') :
    AdvSpaceInv n (steps + 1) (cfg', st.2) ∧
      (∃ extra, st.2 = st.2 ++ extra) ∧
      (steps < 2 ^ n → (st.2.map Prod.fst).Nodup → (st.2.map Prod.fst).Nodup) :=
  ⟨⟨hcfg', Nat.le_succ_of_le h.len_le, h.key_len⟩, ⟨[], by simp⟩, fun _ hnd => hnd⟩

private theorem advStep_space_step {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State ExactQueryOp) {n steps : ℕ}
    {st : FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)}
    (h : AdvSpaceInv n steps st) :
    AdvSpaceInv n (steps + 1) (advStep machine n st) ∧
      (∃ extra, (advStep machine n st).2 = st.2 ++ extra) ∧
      (steps < 2 ^ n → (st.2.map Prod.fst).Nodup →
        ((advStep machine n st).2.map Prod.fst).Nodup) := by
  have hlen_le := h.len_le
  unfold advStep advStepBranch
  cases hpq : machine.pendingQuery st.1 with
  | none =>
    refine advStep_noop_inv h ?_
    unfold MultiTapePTM.localStep
    unfold MultiTapePTM.pendingQuery at hpq
    cases hs : st.1.tapes.state with
    | none => exact h.space.mono le_rfl (Nat.le_succ _) le_rfl
    | some ctrl =>
      simp only [hs, Option.map_some] at hpq ⊢
      cases htr : machine.tr ctrl st.1.tapes.inputSymbol st.1.tapes.workTapeSymbols
          st.1.answerSymbols false with
      | step action sym move => exact h.space.step action sym move
      | query op next => simp [htr] at hpq
  | some q =>
    rcases q with ⟨op, next⟩
    cases op with
    | mq =>
      dsimp only
      split_ifs with hlen
      · cases hl : st.2.lookup (st.1.channels .mq).1 with
        | some b => exact advStep_noop_inv h (h.space.receive .mq next [b] (by simp))
        | none =>
          refine ⟨⟨h.space.receive .mq next [false] (by simp), by simp; omega,
            key_len_append_singleton h.key_len hlen⟩, ⟨[((st.1.channels .mq).1, false)], rfl⟩,
            fun _ hnd => nodup_append_fresh hnd fun p hp => ?_⟩
          exact (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hl p hp)).symm
      · exact advStep_noop_inv h (h.space.receive .mq next [false] (by simp))
    | eq =>
      dsimp only
      cases decodeValidBoolCircuit n (st.1.channels .eq).1 with
      | none => exact advStep_noop_inv h (h.space.receive .eq next [false] (by simp))
      | some code =>
        dsimp only
        cases hfind : st.2.find? (fun p => evalCodeBit code p.1 != p.2) with
        | some p =>
          exact advStep_noop_inv h (h.space.receive .eq next (true :: p.1)
            (by simp [h.key_len p (List.mem_of_find?_eq_some hfind)]))
        | none =>
          exact ⟨⟨h.space.receive .eq next (true :: findFresh n st.2)
            (by simp [length_findFresh]), by simp; omega,
            key_len_append_singleton h.key_len (length_findFresh n st.2)⟩,
            ⟨[(findFresh n st.2, !evalCodeBit code (findFresh n st.2))], rfl⟩,
            fun hbound hnd =>
              nodup_append_fresh hnd (findFresh_not_mem (lt_of_le_of_lt hlen_le hbound))⟩

private theorem advStep_space_iterate {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State ExactQueryOp) (n i : ℕ) :
    AdvSpaceInv n i
      ((advStep machine n)^[i] (FiniteConfig.init machine.initial (encUnary n), [])) := by
  induction i with
  | zero =>
    refine ⟨?_, by simp, by simp⟩
    change FiniteConfig.SpaceBound n 0 (n + 1) (FiniteConfig.init machine.initial (encUnary n))
    simpa only [encUnary_apply, List.length_replicate] using
      FiniteConfig.spaceBound_init machine.initial (encUnary n) (n + 1)
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (advStep_space_step machine ih).1

private theorem advStep_nodup_iterate {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State ExactQueryOp) {n i : ℕ} (hi : i ≤ 2 ^ n) :
    (((advStep machine n)^[i]
      (FiniteConfig.init machine.initial (encUnary n), [])).2.map Prod.fst).Nodup := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (advStep_space_step machine (advStep_space_iterate machine n i)).2.2
      (Nat.lt_of_succ_le hi) (ih (Nat.le_of_succ_le hi))

private theorem advStep_table_prefix {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State ExactQueryOp) (n T : ℕ) :
    ∀ i ≤ T, ∃ extra,
      ((advStep machine n)^[T] (FiniteConfig.init machine.initial (encUnary n), [])).2 =
        ((advStep machine n)^[i] (FiniteConfig.init machine.initial (encUnary n), [])).2 ++
          extra := by
  intro i hi
  induction T with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    exact ⟨[], by simp⟩
  | succ T ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · exact ⟨[], by simp⟩
    · obtain ⟨e₁, he₁⟩ := ih (Nat.le_of_lt_succ hlt)
      obtain ⟨e₂, he₂⟩ := (advStep_space_step machine (advStep_space_iterate machine n T)).2.1
      rw [Function.iterate_succ_apply', he₂, he₁, List.append_assoc]
      exact ⟨e₁ ++ e₂, rfl⟩

private theorem advFinalize_spec {n : ℕ} {out : List Bool} {M : List (List Bool × Bool)}
    (hM : M.length < 2 ^ n) (hkey : ∀ p ∈ M, p.1.length = n) (hnodup : (M.map Prod.fst).Nodup) :
    (∃ extra, advFinalize n out M = M ++ extra) ∧
    (∀ p ∈ advFinalize n out M, p.1.length = n) ∧
    ((advFinalize n out M).map Prod.fst).Nodup ∧
    ∀ H : Circuit signature n 1, out = encCircuit 1 ⟨n, H⟩ →
      ∃ z : BitString n,
        H.eval interpretation z 0 ≠
          ((advFinalize n out M).lookup (List.ofFn z)).getD false := by
  unfold advFinalize
  cases hdec : decodeValidBoolCircuit n out with
  | none =>
    dsimp only
    refine ⟨⟨[], by simp⟩, hkey, hnodup, fun H hout => ?_⟩
    rw [hout, decodeValidBoolCircuit_encCircuit] at hdec
    cases hdec
  | some code =>
    dsimp only
    cases hfind : M.find? (fun p => evalCodeBit code p.1 != p.2) with
    | some p =>
      dsimp only
      have hpmem : p ∈ M := List.mem_of_find?_eq_some hfind
      have hnetrue := List.find?_some hfind
      have hne : evalCodeBit code p.1 ≠ p.2 := bne_iff_ne.mp hnetrue
      refine ⟨⟨[], by simp⟩, hkey, hnodup, fun H hout => ?_⟩
      rw [hout, decodeValidBoolCircuit_encCircuit] at hdec
      obtain rfl : H.code = code := Option.some.inj hdec
      refine ⟨BitString.ofList n p.1, ?_⟩
      rw [BitString.ofFn_ofList (hkey p hpmem), (List.lookup_eq_some_iff_mem hnodup).mpr hpmem,
        Option.getD_some, ← evalCodeBit_circuit, BitString.ofFn_ofList (hkey p hpmem)]
      exact hne
    | none =>
      dsimp only
      have hfresh := findFresh_not_mem hM
      refine ⟨⟨[(findFresh n M, !evalCodeBit code (findFresh n M))], rfl⟩,
        key_len_append_singleton hkey (length_findFresh n M),
        nodup_append_fresh hnodup hfresh, fun H hout => ?_⟩
      rw [hout, decodeValidBoolCircuit_encCircuit] at hdec
      obtain rfl : H.code = code := Option.some.inj hdec
      refine ⟨BitString.ofList n (findFresh n M), ?_⟩
      rw [BitString.ofFn_ofList (length_findFresh n M), List.lookup_append,
        List.lookup_eq_none_of_forall_ne hfresh, Option.none_or,
        List.lookup_cons_self, Option.getD_some, ← evalCodeBit_circuit,
        BitString.ofFn_ofList (length_findFresh n M)]
      cases evalCodeBit H.code (findFresh n M) <;> decide

/-- Stateless oracle derived from the completed adversarial table `M_done`, agreeing step-for-step
with the online adversarial simulation. -/
private noncomputable def statelessAdvOracle (n : ℕ) (M_done : List (List Bool × Bool)) :
    ExactQueryOp × List Bool → List Bool
  | (.mq, q) => if q.length = n then [(M_done.lookup q).getD false] else [false]
  | (.eq, w) =>
    match decodeValidBoolCircuit n w with
    | none => [false]
    | some code =>
      match M_done.find? fun p => evalCodeBit code p.1 != p.2 with
      | some p => true :: p.1
      | none =>
        open Classical in
        if h : ∃ z : BitString n,
            evalCodeBit code (List.ofFn z) ≠ (M_done.lookup (List.ofFn z)).getD false then
          true :: List.ofFn h.choose
        else [false]

private theorem validExactOracle_statelessAdvOracle {n : ℕ} {M_done : List (List Bool × Bool)}
    (hkey : ∀ p ∈ M_done, p.1.length = n) (hnodup : (M_done.map Prod.fst).Nodup) :
    ValidExactOracle n (fun x : BitString n => (M_done.lookup (List.ofFn x)).getD false)
      (statelessAdvOracle n M_done) := by
  have hmem_eval (H : Circuit signature n 1) {p : List Bool × Bool} (hp : p ∈ M_done) :
      H.eval interpretation (BitString.ofList n p.1) 0 = evalCodeBit H.code p.1 ∧
        (M_done.lookup (List.ofFn (BitString.ofList n p.1))).getD false = p.2 := by
    rw [BitString.ofFn_ofList (hkey p hp), (List.lookup_eq_some_iff_mem hnodup).mpr hp,
      Option.getD_some, ← evalCodeBit_circuit, BitString.ofFn_ofList (hkey p hp)]
    exact ⟨rfl, rfl⟩
  refine ⟨fun q => by simp only [statelessAdvOracle]; split_ifs with hq <;>
      [rw [BitString.ofFn_ofList hq]; rfl], fun H hH => ?_, fun H hH => ?_,
    fun w hw => by simp only [statelessAdvOracle, decodeValidBoolCircuit_eq_none_of_not_enc hw]⟩
  · have hnone : M_done.find? (fun p => evalCodeBit H.code p.1 != p.2) = none :=
      List.find?_eq_none.mpr fun p hp => by
        obtain ⟨h1, h2⟩ := hmem_eval H hp
        simp [← h1, ← h2, hH (BitString.ofList n p.1)]
    have hnoex : ¬∃ z : BitString n,
        evalCodeBit H.code (List.ofFn z) ≠ (M_done.lookup (List.ofFn z)).getD false :=
      fun ⟨z, hz⟩ => hz ((evalCodeBit_circuit H z).trans (hH z))
    simp [statelessAdvOracle, decodeValidBoolCircuit_encCircuit, hnone, hnoex]
  · simp only [statelessAdvOracle, decodeValidBoolCircuit_encCircuit]
    cases hf : M_done.find? (fun p => evalCodeBit H.code p.1 != p.2) with
    | some p =>
      have hp := List.mem_of_find?_eq_some hf
      have hne := List.find?_some hf
      obtain ⟨h1, h2⟩ := hmem_eval H hp
      exact ⟨BitString.ofList n p.1, by rw [BitString.ofFn_ofList (hkey p hp)], by
        rw [h1, h2]; exact bne_iff_ne.mp hne⟩
    | none =>
      have hex : ∃ z : BitString n,
          evalCodeBit H.code (List.ofFn z) ≠ (M_done.lookup (List.ofFn z)).getD false :=
        let ⟨x, hx⟩ := hH; ⟨x, by rwa [evalCodeBit_circuit]⟩
      simp only [hex, ↓reduceDIte]
      exact ⟨hex.choose, rfl, by simpa only [evalCodeBit_circuit] using hex.choose_spec⟩

/-- One-step agreement between `advStep` and `machine.answerStep (statelessAdvOracle n M_done)`
whenever `(advStep machine n st).2` is a prefix of `M_done`. -/
private theorem advStep_fst_eq_answerStep_of_prefix {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State ExactQueryOp) {n : ℕ}
    {st : FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)}
    {M_done suffix : List (List Bool × Bool)}
    (hpref : M_done = (advStep machine n st).2 ++ suffix) :
    (advStep machine n st).1 = machine.answerStep (statelessAdvOracle n M_done) st.1 := by
  unfold advStep advStepBranch MultiTapePTM.pendingQuery MultiTapePTM.localStep at hpref ⊢
  unfold MultiTapePTM.answerStep
  cases hst : st.1.tapes.state with
  | none => rfl
  | some ctrl =>
    simp only [Option.map_some] at hpref ⊢
    cases htr : machine.tr ctrl st.1.tapes.inputSymbol st.1.tapes.workTapeSymbols
        st.1.answerSymbols false with
    | step action sym move => rfl
    | query op next =>
      cases op with
      | mq =>
        simp only [statelessAdvOracle]
        split_ifs with hq
        · cases hl : st.2.lookup (st.1.channels .mq).1 with
          | some b =>
            simp only [Option.map_some, hst, htr, hq, ↓reduceIte, hl] at hpref
            rw [hpref, List.lookup_append, hl, Option.some_or, Option.getD_some]
          | none =>
            simp only [Option.map_some, hst, htr, hq, ↓reduceIte, hl] at hpref
            rw [hpref, List.lookup_append, List.lookup_append, hl, Option.none_or,
              List.lookup_cons_self, Option.some_or, Option.getD_some]
        · rfl
      | eq =>
        simp only [statelessAdvOracle]
        cases hdec : decodeValidBoolCircuit n (st.1.channels .eq).1 with
        | none => rfl
        | some code =>
          cases hf : st.2.find? (fun p => evalCodeBit code p.1 != p.2) with
          | some p =>
            simp only [Option.map_some, hst, htr, hdec, hf] at hpref
            simp only [hpref, List.find?_append, hf, Option.some_or]
          | none =>
            simp only [Option.map_some, hst, htr, hdec, hf] at hpref
            simp [hpref, List.append_assoc, List.find?_append, hf]

/-- Every step of `advStep` produces the exact same machine configuration as `machine.answerStep`
against the stateless oracle `statelessAdvOracle n M_done`. -/
private theorem advStep_iterate_fst_eq_answerStep {k : ℕ} {State : Type}
    (machine : MultiTapePTM k Bool State ExactQueryOp) {n T : ℕ} (hT : T + 1 ≤ 2 ^ n) :
    let finalSt := (advStep machine n)^[T] (FiniteConfig.init machine.initial (encUnary n), [])
    let M_done := advFinalize n finalSt.1.tapes.output finalSt.2
    ∀ i ≤ T,
      ((advStep machine n)^[i] (FiniteConfig.init machine.initial (encUnary n), [])).1 =
        (machine.answerStep (statelessAdvOracle n M_done))^[i]
          (FiniteConfig.init machine.initial (encUnary n)) := by
  intro finalSt M_done i hi
  have hinvT := advStep_space_iterate machine n T
  obtain ⟨⟨efin, hefin⟩, -, -, -⟩ :=
    advFinalize_spec (out := finalSt.1.tapes.output)
      (lt_of_le_of_lt hinvT.len_le (by omega)) hinvT.key_len
      (advStep_nodup_iterate machine (by omega))
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih (Nat.le_of_succ_le hi)]
    obtain ⟨esuff, hesuff⟩ := advStep_table_prefix machine n T (i + 1) hi
    exact advStep_fst_eq_answerStep_of_prefix machine (suffix := esuff ++ efin) <| by
      change advFinalize n finalSt.1.tapes.output finalSt.2 = _
      rw [hefin, hesuff, List.append_assoc, Function.iterate_succ_apply']

/-! ### Polynomial-time padded adversarial evaluator -/

section AdvPolyTime

open ComputableInPolyTime

private theorem computableInPolyTime_findFresh :
    ComputableInPolyTime (fun p : ℕ × List (List Bool × Bool) => findFresh p.1 p.2)
      (encProd encUnary (encList (encProd encBits encBool))) encBits := by
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => BitString.lowBits p.1 p.2)
      (encProd encUnary encUnary) encBits :=
    ComputableInPolyTime.bitsLow (fst encUnary encUnary)
      (unary_to_binary.comp (snd encUnary encUnary))
  realize_ppt [findFresh]

private theorem computableInPolyTime_evalCodeBit :
    ComputableInPolyTime
      (fun p : (List (Boolean.Op × List ℕ) × List ℕ) × List Bool => evalCodeBit p.1 p.2)
      (encProd Boolean.encCode encBits) encBool := by
  have hgates : ComputableInPolyTime
      (fun p : (List (Boolean.Op × List ℕ) × List ℕ) × List Bool => p.1.1)
      (encProd Boolean.encCode encBits) (encList Boolean.encGate) := by realize_ppt
  have hout : ComputableInPolyTime
      (fun p : (List (Boolean.Op × List ℕ) × List ℕ) × List Bool => p.1.2.getD 0 0)
      (encProd Boolean.encCode encBits) encNat := by realize_ppt
  exact Boolean.computableInPolyTime_evalOutput (snd Boolean.encCode encBits) hgates hout

private theorem computableInPolyTime_advStep {k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapePTM k Bool State ExactQueryOp) :
    ComputableInPolyTime
      (fun u : ℕ × (FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) =>
        advStep machine u.1 u.2)
      (encProd encUnary (encProd encFiniteConfig (encList (encProd encBits encBool))))
      (encProd encFiniteConfig (encList (encProd encBits encBool))) := by
  have _ := computableInPolyTime_decodeValidBoolCircuit
  have _ := computableInPolyTime_evalCodeBit
  have _ := computableInPolyTime_findFresh
  have _ := machine.localStep_pt
  have _ := machine.pendingQuery_pt
  refine finite_cases
    (tag := fun u : ℕ × (FiniteConfig k Bool State ExactQueryOp × List (List Bool × Bool)) =>
      machine.pendingQuery u.2.1)
    (branch := fun pq u => advStepBranch machine pq u.1 u.2) (by realize_ppt) ?_
  rintro (_ | ⟨op, next⟩)
  · realize_ppt [advStepBranch]
  · have _ := finiteConfig_receive (k := k) (State := State) (Oracle := ExactQueryOp)
      (fst encFiniteConfig encBits) (snd encFiniteConfig encBits) op next
    have _ : ComputableInPolyTime (fun b : Bool => ([b] : List Bool)) encBool encBits :=
      (ComputableInPolyTime.id' (encIn := encBool)).of_enc_eq fun _ => rfl
    cases op <;> realize_ppt [advStepBranch]

private theorem computableInPolyTime_advFinalize :
    ComputableInPolyTime
      (fun u : (ℕ × List Bool) × List (List Bool × Bool) => advFinalize u.1.1 u.1.2 u.2)
      (encProd (encProd encUnary encBits) (encList (encProd encBits encBool)))
      (encList (encProd encBits encBool)) := by
  have _ := computableInPolyTime_decodeValidBoolCircuit
  have _ := computableInPolyTime_evalCodeBit
  have _ := computableInPolyTime_findFresh
  realize_ppt [advFinalize]

/-- Padded diagonal evaluator: on `(x, T)`, runs the adversarial simulator for `T` steps at length
`n = x.length`, finalizes against the output hypothesis, and returns `M_done.lookup x`. -/
private def advEval {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State ExactQueryOp)
    (p : List Bool × ℕ) : Bool :=
  let n := p.1.length
  let finalSt := (advStep machine n)^[p.2] (FiniteConfig.init machine.initial (encUnary n), [])
  let M_done := advFinalize n finalSt.1.tapes.output finalSt.2
  (M_done.lookup p.1).getD false

private theorem computableInPolyTime_advEval {k : ℕ} {State : Type} [Finite State]
    (machine : MultiTapePTM k Bool State ExactQueryOp) :
    ComputableInPolyTime (advEval machine) (encProd encBits encUnary) encBool := by
  obtain ⟨cf, hcf⟩ :=
    length_encFiniteConfig_le (k := k) (State := State) (Oracle := ExactQueryOp)
  have hinit : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        (FiniteConfig.init (k := k) (Oracle := ExactQueryOp) machine.initial (encUnary p.1.length),
          ([] : List (List Bool × Bool))))
      (encProd encBits encUnary) (encProd encFiniteConfig (encList (encProd encBits encBool))) :=
    (finiteConfig_init
      ((bitsReplicate true).comp (length_bits.comp (fst encBits encUnary))) machine.initial).prod
      (const [])
  have hB : PolyBounded (fun p : List Bool × ℕ => (encProd encBits encUnary p).length)
      (fun p : List Bool × ℕ =>
        (2 * cf + 6) * ((encProd encBits encUnary p).length + 2) ^ 2) :=
    PolyBounded.of_polynomiallyBounded_comp
      (p := fun n => (2 * cf + 6) * (n + 2) ^ 2) (by fun_prop) PolyBounded.self
  have hiter := iterateWith (par := fun p : List Bool × ℕ => p.1.length)
    (count := fun p : List Bool × ℕ => p.2) (by realize_ppt) (by realize_ppt) hinit
    (computableInPolyTime_advStep machine) hB fun p i hi => by
    have hinv := advStep_space_iterate machine p.1.length i
    set L := (encProd encBits encUnary p).length
    have hn_le : p.1.length ≤ L := by enc_len [L]
    have hi_le : i ≤ L := hi.trans (by enc_len [L])
    have hcfg_le := (hcf _ _ _ _ hinv.space).trans (Nat.mul_le_mul_left cf (by omega :
      p.1.length + i + (p.1.length + 1) + 1 ≤ 3 * L + 2))
    have hM_le := ((length_encList_le (encProd encBits encBool) _ (b := 2 * p.1.length + 2)
      fun q hq => by have := hinv.key_len q hq; enc_len).trans
      (Nat.mul_le_mul_right _ hinv.len_le)).trans
      (Nat.mul_le_mul hi_le (by omega : 2 * (2 * p.1.length + 2) + 1 ≤ 4 * L + 5))
    change (encProd encFiniteConfig (encList (encProd encBits encBool)) _).length ≤ _
    rw [length_encProd]
    nlinarith
  have _ := computableInPolyTime_advFinalize
  realize_ppt [advEval]

end AdvPolyTime

/-! ### Exact-learning-to-lower-bound diagonalization -/

/-- Deterministic `MQ + EQ` exact learning in unary-computable time `T` yields an
almost-everywhere `DTIME(poly(T))` lower bound (multi-tape diagonalization after
[KlivansKothariOliveira2013] and [FortnowKlivans2009]; primary-source locators not yet checked):
if `fun x : List Bool => T x.length` is computable from `encBits` to `encUnary` within time
`tT x.length` and space `sT x.length` and satisfies `∀ᶠ n, T n + 1 ≤ 2 ^ n`, and `C_slice` is
exact-learnable in time `T`, then for some `D : ℕ` there exists a language
`L ∈ DTIME encBits (fun n => tT n + (n + T n + 1) ^ D)` such that `∀ᶠ n, L.slice n ∉ C_slice n`.
(Multi-tape simulation incurs polynomial overhead `(n + T n + 1) ^ D` over `T`.) -/
theorem exists_mem_DTIME_poly_ae_notMem_of_exactLearnable
    {C_slice : ∀ n, Set (BooleanFunction n)} {T tT sT : ℕ → ℕ}
    (hT_comp : ComputableInOWithOutput (fun x : List Bool => T x.length) encBits encUnary
      (fun x => tT x.length) (fun x => sT x.length))
    (hT_lt : ∀ᶠ n : ℕ in atTop, T n + 1 ≤ 2 ^ n)
    (hlearn : ExactLearnableInDTIME C_slice T) :
    ∃ (D : ℕ) (L : Language Bool),
      (L : Set (List Bool)) ∈ DTIME encBits (fun n => tT n + (n + T n + 1) ^ D) ∧
      ∀ᶠ n : ℕ in atTop, L.slice n ∉ C_slice n := by
  obtain ⟨k, State, hfinite, machine, hmachine⟩ := hlearn
  let L : Language Bool := {x : List Bool | advEval machine (x, T x.length) = true}
  obtain ⟨Tadv, Sadv, hTadv, -, hadvO⟩ :=
    (computableInPolyTime_advEval machine).exists_computableInO
  obtain ⟨c₁, d₁, hc₁⟩ := hTadv.exists_le
  have hcomp := hadvO.comp
    ((ComputableInOWithOutput.of_eq (f := fun x : List Bool => x) (encMid := encBits) fun _ =>
      rfl).prod
      hT_comp)
  refine ⟨max d₁ 1, L, DTIME_mono_of_le_mul_add (C := c₁ * 2 ^ d₁ + 3)
    (fun _ => Nat.le_add_right _ _) (setOf_mem_DTIME_of_computableInO
      (t := fun n => (c₁ * 2 ^ d₁ + 3) * (tT n + (n + T n + 1) ^ max d₁ 1)) hcomp fun x => ?_), ?_⟩
  · have hlen : (encProd encBits encUnary (x, T x.length)).length + 1 ≤
        2 * (x.length + T x.length + 1) := by enc_len
    have hpow1 : ((encProd encBits encUnary (x, T x.length)).length + 1) ^ d₁ ≤
        2 ^ d₁ * (x.length + T x.length + 1) ^ max d₁ 1 :=
      ((Nat.pow_le_pow_left hlen d₁).trans_eq (Nat.mul_pow ..)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
    have hlin : x.length ≤ (x.length + T x.length + 1) ^ max d₁ 1 :=
      (by omega : x.length ≤ x.length + T x.length + 1).trans
        (Nat.le_self_pow (by omega) _)
    have hTadv_le := ((hc₁ (x, T x.length)).trans (Nat.mul_le_mul_left c₁ hpow1)).trans_eq
      (Nat.mul_assoc c₁ _ _).symm
    dsimp only [Function.comp_apply, encBits_apply]
    have hmul : (c₁ * 2 ^ d₁ + 3) * (tT x.length + (x.length + T x.length + 1) ^ max d₁ 1) =
        (c₁ * 2 ^ d₁) * tT x.length + 3 * tT x.length +
          c₁ * 2 ^ d₁ * (x.length + T x.length + 1) ^ max d₁ 1 +
          3 * (x.length + T x.length + 1) ^ max d₁ 1 := by ring
    omega
  · filter_upwards [hmachine, hT_lt] with n hlearn_n hTn hmem
    set finalSt := (advStep machine n)^[T n] (FiniteConfig.init machine.initial (encUnary n), [])
    set M_done := advFinalize n finalSt.1.tapes.output finalSt.2
    have hinvT := advStep_space_iterate machine n (T n)
    obtain ⟨-, hkey_done, hnodup_done, hdefeat⟩ :=
      advFinalize_spec (out := finalSt.1.tapes.output)
        (lt_of_le_of_lt hinvT.len_le (by omega)) hinvT.key_len
        (advStep_nodup_iterate machine (by omega))
    have hslice_eq : L.slice n = fun x : BitString n => (M_done.lookup (List.ofFn x)).getD false :=
      funext fun x => by
        rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
        change advEval machine (List.ofFn x, T (List.ofFn x).length) = true ↔ _
        simp only [advEval, List.length_ofFn, finalSt, M_done]
    obtain ⟨H, hout, hcomp⟩ := hlearn_n (L.slice n) hmem (statelessAdvOracle n M_done)
      (hslice_eq ▸ validExactOracle_statelessAdvOracle hkey_done hnodup_done)
    rw [machine.interpret_run_pure_false,
      ← advStep_iterate_fst_eq_answerStep machine hTn (T n) le_rfl] at hout
    obtain ⟨z, hz⟩ := hdefeat H hout
    have heq := Circuit.computes_single_iff.mp hcomp z
    rw [hslice_eq] at heq
    exact hz heq

/-- Polynomial-time deterministic `MQ + EQ` exact learning yields an almost-everywhere lower bound
in `P` (corollary of `exists_mem_DTIME_poly_ae_notMem_of_exactLearnable`). -/
theorem exists_mem_P_ae_notMem_of_exactLearnable_poly
    {C_slice : ∀ n, Set (BooleanFunction n)} {T : ℕ → ℕ}
    (hT : ComputableInPolyTime (fun x : List Bool => T x.length) encBits encUnary)
    (hlearn : ExactLearnableInDTIME C_slice T) :
    ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ P encBits ∧
      ∀ᶠ n : ℕ in atTop, L.slice n ∉ C_slice n := by
  obtain ⟨tT, sT, htT, hsT, hTO⟩ := hT.exists_computableInO
  obtain ⟨cT, dT, hcT⟩ := htT.exists_le
  obtain ⟨cS, dS, hcS⟩ := hsT.exists_le
  have hT_pb : PolynomiallyBounded (fun n => T n + 1) := by
    obtain ⟨cL, dL, hcL⟩ := hT.polyBounded_length.exists_le
    refine (polynomiallyBounded_iff_le.mpr ⟨cL + 1, dL, fun n => ?_⟩)
    have := hcL (List.replicate n false)
    simp only [encUnary_apply, encBits_apply, List.length_replicate] at this
    have : 1 ≤ (n + 1) ^ dL := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  have hT_lt : ∀ᶠ n : ℕ in atTop, T n + 1 ≤ 2 ^ n :=
    hT_pb.eventually_lt_two_pow.mono fun _ h => h.le
  obtain ⟨D, L, hL_dtime, hL_hard⟩ := exists_mem_DTIME_poly_ae_notMem_of_exactLearnable
    (tT := fun n => cT * (n + 1) ^ dT) (sT := fun n => cS * (n + 1) ^ dS)
    (hTO.mono_le (fun x => hcT x) (fun x => hcS x)) hT_lt hlearn
  have hbound_pb : PolynomiallyBounded fun n => cT * (n + 1) ^ dT + (n + T n + 1) ^ D := by
    have hT_pb' : PolynomiallyBounded T := hT_pb.mono_of_le fun n => Nat.le_succ (T n)
    fun_prop
  obtain ⟨kP, hkP⟩ := hbound_pb
  exact ⟨L, mem_P_iff_exists_mem_DTIME.mpr ⟨kP, DTIME_mono_of_eventually_le hkP hL_dtime⟩, hL_hard⟩

/-- Subexponential deterministic `MQ + EQ` exact learning (`2 ^ Nat.nthRoot r n`, `r ≥ 2`) yields
an almost-everywhere lower bound in `DTIME (2 ^ Nat.nthRoot (r - 1) n) ∩ E` (corollary of
`exists_mem_DTIME_poly_ae_notMem_of_exactLearnable`). -/
theorem exists_mem_DTIME_subexp_ae_notMem_of_exactLearnable
    {C_slice : ∀ n, Set (BooleanFunction n)} {r : ℕ} (hr : 2 ≤ r)
    (hlearn : ExactLearnableInDTIME C_slice (fun n => 2 ^ Nat.nthRoot r n)) :
    ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ DTIME encBits (fun n => 2 ^ Nat.nthRoot (r - 1) n) ∧
      (L : Set (List Bool)) ∈ E encBits ∧
      ∀ᶠ n : ℕ in atTop, L.slice n ∉ C_slice n := by
  have hν_pt : ComputableInPolyTime (fun x : List Bool => Nat.nthRoot r x.length)
      encBits encUnary :=
    (ComputableInPolyTime.unary_nthRoot r).comp ComputableInPolyTime.length_bits
  obtain ⟨Tν, Sν, hTν, hSν, hνO⟩ := hν_pt.exists_computableInO
  obtain ⟨cν, dν, hcν⟩ := hTν.exists_le
  obtain ⟨cS, dS, hcS⟩ := hSν.exists_le
  let tT : ℕ → ℕ :=
    fun n => cν * (n + 1) ^ dν + (Nat.nthRoot r n + 1) * 2 ^ Nat.nthRoot r n
  let sT : ℕ → ℕ := fun n => cS * (n + 1) ^ dS + 2 ^ Nat.nthRoot r n
  have hT_comp :
    ComputableInOWithOutput (fun x : List Bool => 2 ^ Nat.nthRoot r x.length) encBits encUnary
      (fun x => tT x.length) (fun x => sT x.length) :=
    (ComputableInOWithOutput.unary_two_pow.comp hνO).mono_le
      (fun x => Nat.add_le_add_right (hcν x) _) (fun x => Nat.add_le_add_right (hcS x) _)
  have hroot_le (k : ℕ) (hk : k ≠ 0) (n : ℕ) : Nat.nthRoot k n ≤ n :=
    (Nat.le_self_pow hk _).trans (Nat.pow_nthRoot_le_iff.mpr (Or.inl hk))
  have hT_lt : ∀ᶠ n : ℕ in atTop, 2 ^ Nat.nthRoot r n + 1 ≤ 2 ^ n :=
    (Nat.eventually_mul_pow_mul_two_pow_nthRoot_le Nat.one_pos (by omega : 1 < r) 2 0 1).mono
      fun n hn => by
        have h1 : 1 ≤ 2 ^ Nat.nthRoot r n := Nat.one_le_two_pow
        have hroot1 : 2 ^ Nat.nthRoot 1 n ≤ 2 ^ n :=
          Nat.pow_le_pow_right two_pos (hroot_le 1 one_ne_zero n)
        simp only [pow_zero, mul_one, one_mul] at hn
        omega
  obtain ⟨D, L, hL_raw, hL_hard⟩ :=
    exists_mem_DTIME_poly_ae_notMem_of_exactLearnable (tT := tT) (sT := sT) hT_comp hT_lt hlearn
  have hL_dtime : (L : Set (List Bool)) ∈ DTIME encBits (fun n => 2 ^ Nat.nthRoot (r - 1) n) := by
    refine DTIME_mono_of_eventually_le ?_ hL_raw
    filter_upwards [
      Nat.eventually_mul_pow_mul_two_pow_nthRoot_le (by omega : 0 < r - 1) (by omega : r - 1 < r)
        (3 * cν) dν 0,
      Nat.eventually_mul_pow_mul_two_pow_nthRoot_le (by omega : 0 < r - 1) (by omega : r - 1 < r)
        3 1 1,
      Nat.eventually_mul_pow_mul_two_pow_nthRoot_le (by omega : 0 < r - 1) (by omega : r - 1 < r)
        (3 * 2 ^ D) D D] with n h1 h2 h3
    have hpow : (n + 2 ^ Nat.nthRoot r n + 1) ^ D ≤
        2 ^ D * (n + 1) ^ D * 2 ^ (D * Nat.nthRoot r n) := by
      have hbase : n + 2 ^ Nat.nthRoot r n + 1 ≤ 2 * (n + 1) * 2 ^ Nat.nthRoot r n := by
        have : 1 ≤ 2 ^ Nat.nthRoot r n := Nat.one_le_two_pow; nlinarith
      exact (Nat.pow_le_pow_left hbase D).trans_eq
        (by rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, mul_comm _ D])
    have h2' : 3 * ((Nat.nthRoot r n + 1) * 2 ^ Nat.nthRoot r n) ≤ 2 ^ Nat.nthRoot (r - 1) n :=
      (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _
        (Nat.add_le_add_right (hroot_le r (by omega) n) 1))).trans
        (by simpa only [pow_one, one_mul, mul_assoc] using h2)
    have h1' : 3 * (cν * (n + 1) ^ dν) ≤ 2 ^ Nat.nthRoot (r - 1) n := by
      simpa only [zero_mul, pow_zero, mul_one, mul_assoc] using h1
    have h3' : 3 * (n + 2 ^ Nat.nthRoot r n + 1) ^ D ≤ 2 ^ Nat.nthRoot (r - 1) n :=
      (Nat.mul_le_mul_left 3 hpow).trans (by simpa only [mul_assoc] using h3)
    dsimp only [tT]
    omega
  have hL_E : (L : Set (List Bool)) ∈ E encBits :=
    mem_E_iff.mpr ⟨1, DTIME_mono (fun n => by
      rw [one_mul]
      exact Nat.pow_le_pow_right two_pos (hroot_le (r - 1) (by omega) n)) hL_dtime⟩
  exact ⟨L, hL_dtime, hL_E, hL_hard⟩

end Cslib.Complexity
