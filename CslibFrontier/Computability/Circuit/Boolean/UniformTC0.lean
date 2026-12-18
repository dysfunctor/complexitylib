/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.WireNumber
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime

import CslibFrontier.Computability.Circuit.Boolean.ThresholdNC1
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Linear
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary -- shake: keep
import CslibFrontier.Tactic.Degree
import CslibFrontier.Tactic.PolyTime

/-!
# `DLOGTIME`-uniform `TC⁰`

Canonical binary direct connection language (DCL) formalization of `DLOGTIME`-uniform `TC⁰` over
`Unbounded.extSignature` (with `Unbounded.extInterpretation majority`), after
[BarringtonImmermanStraubing1990], [Vollmer1999, Definition 4.28], and [Allender1999].

Every numeric field of `TC0DCLQuery`—including the input length `inputLen`—is encoded in **binary**
(`encNat`), so linear time `DTIME encTC0DCLQuery id` corresponds to `O(log n)` time on
polynomial-size circuits.

## Main definitions

* `Cslib.Circuits.Boolean.TC0GateKind`, `TC0GateKind.ofExtOp`, `TC0GateKind.toNat`: gate operation
  tags in `Unbounded.extSignature`.
* `Cslib.Circuits.Boolean.TC0DCLQuery`, `Cslib.Circuits.Boolean.encTC0DCLQuery`: binary-encoded
  direct connection query structure.
* `Cslib.Circuits.Boolean.directConnectionLanguage`: direct connection language of a single-output
  `Unbounded.extSignature` circuit family.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformTC0`: `DLOGTIME`-uniform `TC⁰`.

## Main results

* `Cslib.Circuits.Boolean.DLOGTIMEUniformTC0_subset_TC0`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformTC0_subset_NC_one`,
  `Cslib.Circuits.Boolean.DLOGTIMEUniformTC0_subset_PPoly`: structural inclusions into `TC⁰`, `NC¹`,
  and `P/poly`.
* `Cslib.Circuits.Boolean.DLOGTIMEUniformTC0_subset_P`: bottom-up polynomial-time evaluation of
  `DLOGTIME`-uniform `TC⁰` circuit families (`DLOGTIMEUniformTC0 ⊆ Complexity.P encBits`).
* `Cslib.Circuits.Boolean.majority_mem_DLOGTIMEUniformTC0`: concrete non-`AC⁰` witness
  `Language.ofSlices majority ∈ DLOGTIMEUniformTC0`.

## References

* [D. A. M. Barrington, N. Immerman, H. Straubing, *On Uniformity within NC¹*]
  [BarringtonImmermanStraubing1990]
* [H. Vollmer, *Introduction to Circuit Complexity*, Definition 4.28][Vollmer1999]
* [E. Allender, *The Permanent Requires Large Uniform Threshold Circuits*][Allender1999]
-/

public section

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM

namespace Cslib.Circuits.Boolean

/-- Gate operation tag in the unbounded-fan-in `TC⁰` basis `Unbounded.extSignature`. -/
inductive TC0GateKind where
  /-- Unary negation gate (`Unbounded.ExtOp.ac .not`). -/
  | not
  /-- Unbounded-fan-in conjunction gate (`Unbounded.ExtOp.ac (.and m)`). -/
  | and
  /-- Unbounded-fan-in disjunction gate (`Unbounded.ExtOp.ac (.or m)`). -/
  | or
  /-- Unbounded-fan-in majority gate (`Unbounded.ExtOp.gate m`). -/
  | maj
  deriving DecidableEq, Repr

/-- Extract the `TC0GateKind` of an extended unbounded-fan-in gate operation. -/
@[expose] def TC0GateKind.ofExtOp : Unbounded.ExtOp → TC0GateKind
  | .ac .not => .not
  | .ac (.and _) => .and
  | .ac (.or _) => .or
  | .gate _ => .maj

/-- Natural code of a `TC0GateKind`: `0` = `not`, `1` = `and`, `2` = `or`, `3` = `maj`. -/
@[expose] def TC0GateKind.toNat : TC0GateKind → ℕ
  | .not => 0
  | .and => 1
  | .or => 2
  | .maj => 3

/-- A query to the binary direct connection language of a single-output `TC⁰` circuit family.
All five numeric fields—including `inputLen`—are encoded in **binary** (`encNat`, never unary):

* `tag = 0` (output wire): `arg0 = ((C inputLen).outputs 0).toNat`, `arg1 = 0`, `arg2 = 0`.
* `tag = 1` (gate kind): `arg0 < (C inputLen).size`, gate `arg0` has `TC0GateKind.toNat = arg1`,
  `arg2 = 0`.
* `tag = 2` (indexed child wire): `arg0 < (C inputLen).size`, `arg1 < arity(arg0)`, and child
  slot `arg1` of gate `arg0` reads wire number `arg2` (`< inputLen + (C inputLen).size`).
* `tag ≥ 3`: rejected. -/
structure TC0DCLQuery where
  /-- Query selector (`0` = output wire, `1` = gate kind, `2` = indexed child wire), in binary. -/
  tag : ℕ
  /-- Circuit input length `n`, in binary (`encNat`). -/
  inputLen : ℕ
  /-- Primary index: output wire number (`tag = 0`) or gate index `g` (`tag = 1, 2`), in binary. -/
  arg0 : ℕ
  /-- Secondary index: `0` (`tag = 0`), gate-kind code (`tag = 1`), or wire slot `j` (`tag = 2`),
  in binary. -/
  arg1 : ℕ
  /-- Tertiary index: `0` (`tag = 0, 1`) or child wire number `v` (`tag = 2`), in binary. -/
  arg2 : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `TC0DCLQuery`: every field is encoded in binary via `encNat`, with the first
four fields framed by `enc_structure`. -/
enc_structure encTC0DCLQuery : TC0DCLQuery where
  tag : encNat,
  inputLen : encNat,
  arg0 : encNat,
  arg1 : encNat,
  arg2 : encNat

/-- **Direct connection language (`DCL`)** of a single-output `TC⁰` circuit family
`C : ∀ n, Circuit Unbounded.extSignature n 1` [BarringtonImmermanStraubing1990], [Vollmer1999],
[Allender1999]. -/
@[expose] def directConnectionLanguage
    (C : ∀ n, Circuit Unbounded.extSignature n 1) : Set TC0DCLQuery :=
  {q | match q.tag with
    | 0 => q.arg0 = ((C q.inputLen).outputs 0).toNat ∧ q.arg1 = 0 ∧ q.arg2 = 0
    | 1 => ∃ hg : q.arg0 < (C q.inputLen).size,
        (TC0GateKind.ofExtOp ((C q.inputLen).program.lines ⟨q.arg0, hg⟩).op).toNat = q.arg1 ∧
        q.arg2 = 0
    | 2 => ∃ (hg : q.arg0 < (C q.inputLen).size)
        (hj : q.arg1 < ((C q.inputLen).program.lines ⟨q.arg0, hg⟩).op.arity),
        (((C q.inputLen).program.lines ⟨q.arg0, hg⟩).wires ⟨q.arg1, hj⟩).toNat = q.arg2
    | _ => False}

/-- **`DLOGTIME`-uniform `TC⁰`**: languages over `Bool` decided by a constant-depth family of
single-output circuits over `Unbounded.extSignature` (interpreted by
`Unbounded.extInterpretation majority`) with polynomially bounded gate count and fan-in
(`(C n).size ≤ s n` and `(C n).FanInAtMost (s n)`) whose binary direct connection language
`directConnectionLanguage C` lies in deterministic linear time `DTIME encTC0DCLQuery id`
[BarringtonImmermanStraubing1990], [Vollmer1999], [Allender1999]. -/
@[expose] def DLOGTIMEUniformTC0 : Set (Language Bool) :=
  {L | ∃ (C : ∀ n, Circuit Unbounded.extSignature n 1) (d : ℕ) (s : ℕ → ℕ),
    PolynomiallyBounded s ∧
    directConnectionLanguage C ∈ Complexity.DTIME encTC0DCLQuery id ∧
    ∀ n, (C n).Computes (Unbounded.extInterpretation majority) (single (L.slice n)) ∧
      (C n).depth ≤ d ∧ (C n).size ≤ s n ∧ (C n).FanInAtMost (s n)}

/-- **`DLOGTIME`-uniform `TC⁰ ⊆ TC⁰`**. -/
theorem DLOGTIMEUniformTC0_subset_TC0 : DLOGTIMEUniformTC0 ⊆ TC0 := by
  rintro L ⟨C, d, s, hs, -, hC⟩
  exact ConstDepth.mem_iff.mpr ⟨d, s, hs, fun n =>
    ⟨C n, (hC n).1, (hC n).2.1, (hC n).2.2.1⟩⟩

/-- **`DLOGTIME`-uniform `TC⁰ ⊆ NC¹`**: every gate has polynomially bounded fan-in, so
`mem_NC_succ_of_majority_fanInAtMost` simulates each gate in logarithmic De Morgan depth. -/
theorem DLOGTIMEUniformTC0_subset_NC_one : DLOGTIMEUniformTC0 ⊆ NC 1 := by
  rintro L ⟨C, d, s, hs, -, hC⟩
  exact mem_NC_succ_of_majority_fanInAtMost (i := 0) (c := d) hs hs fun n =>
    ⟨C n, (hC n).1, by simpa only [pow_zero, mul_one] using (hC n).2.1,
      (hC n).2.2.1, (hC n).2.2.2⟩

/-- **`DLOGTIME`-uniform `TC⁰ ⊆ P/poly`**. -/
theorem DLOGTIMEUniformTC0_subset_PPoly : DLOGTIMEUniformTC0 ⊆ PPoly :=
  DLOGTIMEUniformTC0_subset_NC_one.trans (NC_subset_PPoly 1)

private def majorityDCLDec (q : TC0DCLQuery) : Bool :=
  (decide (q.tag = 0) && decide (q.arg0 = q.inputLen) &&
    decide (q.arg1 = 0) && decide (q.arg2 = 0)) ||
  (decide (q.tag = 1) && decide (q.arg0 = 0) &&
    decide (q.arg1 = 3) && decide (q.arg2 = 0)) ||
  (decide (q.tag = 2) && decide (q.arg0 = 0) &&
    decide (q.arg1 < q.inputLen) && decide (q.arg2 = q.arg1))

private theorem majorityDCLDec_deg :
    ComputableInDegree majorityDCLDec encTC0DCLQuery encBool 1 1 := by
  degree [majorityDCLDec]

private theorem directConnectionLanguage_majority_eq :
    directConnectionLanguage (fun n => Circuit.oneGate (σ := Unbounded.extSignature) (.gate n) id) =
      {q | majorityDCLDec q = true} := by
  ext ⟨tag, n, a0, a1, a2⟩
  simp only [directConnectionLanguage, Set.mem_ofPred_eq, majorityDCLDec, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  match tag with
  | 0 =>
    simp only [Circuit.oneGate, Wire.toNat_gate, Fin.val_zero, Nat.add_zero, true_and,
      OfNat.zero_ne_ofNat, false_and, or_false]
    tauto
  | 1 =>
    simp only [Circuit.oneGate, Nat.one_ne_zero, false_and, true_and, Nat.reduceEqDiff,
      false_or, or_false]
    exact ⟨fun ⟨hg, hk, ha2⟩ => by
        obtain rfl : a0 = 0 := by omega
        exact ⟨⟨rfl, hk.symm⟩, ha2⟩,
      fun ⟨⟨h0, h1⟩, h2⟩ => by subst h0 h1; exact ⟨Nat.zero_lt_one, rfl, h2⟩⟩
  | 2 =>
    simp only [Circuit.oneGate, Nat.reduceEqDiff, false_and, false_or, true_and]
    exact ⟨fun ⟨hg, hj, hw⟩ => by
        obtain rfl : a0 = 0 := by omega
        exact ⟨⟨rfl, hj⟩, hw.symm⟩,
      fun ⟨⟨h0, hj⟩, h2⟩ => by subst h0 h2; exact ⟨Nat.zero_lt_one, hj, rfl⟩⟩
  | tag + 3 =>
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, false_and,
      Nat.reduceEqDiff, or_self]

/-- Translating gate operations along a signature homomorphism `φ` preserves indexed incoming
wire numbers `(j, v)` at every gate `k` of a program. -/
theorem exists_wires_mapOp {σ τ : Signature} (φ : Signature.Hom σ τ) {n g : ℕ}
    (p : Program σ n g) (k : Fin g) (j v : ℕ) :
    (∃ hj : j < τ.Arity ((p.mapOp φ).lines k).op,
      (((p.mapOp φ).lines k).wires ⟨j, hj⟩).toNat = v) ↔
    (∃ hj : j < σ.Arity (p.lines k).op, ((p.lines k).wires ⟨j, hj⟩).toNat = v) := by
  have h := Program.lines_mapOp (φ := φ) p k
  revert h
  generalize (p.mapOp φ).lines k = L
  rintro rfl
  rcases p.lines k with ⟨op, wires⟩
  exact ⟨fun ⟨hj, hw⟩ => ⟨(φ.arity_eq op) ▸ hj, hw⟩,
    fun ⟨hj, hw⟩ => ⟨(φ.arity_eq op).symm ▸ hj, hw⟩⟩

/-- The binary direct connection language of the single-gate `Unbounded.extSignature` circuit
family `fun n => Circuit.oneGate (.gate n) id` is decidable in linear time (`DTIME encTC0DCLQuery
id`), shared by `majority_mem_DLOGTIMEUniformTC0` and modular-counting single-gate witnesses. -/
theorem directConnectionLanguage_oneGate_mem_DTIME :
    directConnectionLanguage
      (fun n => Circuit.oneGate (σ := Unbounded.extSignature) (.gate n) id) ∈
      Complexity.DTIME encTC0DCLQuery id := by
  rw [directConnectionLanguage_majority_eq]
  exact Complexity.setOf_mem_DTIME_of_computableInO majorityDCLDec_deg.inO_one fun _ => le_rfl

/-- **`Language.ofSlices majority` lies in `DLOGTIMEUniformTC0`**: a single majority gate of fan-in
`n` whose binary direct connection language is decided in linear time. -/
theorem majority_mem_DLOGTIMEUniformTC0 :
    Language.ofSlices majority ∈ DLOGTIMEUniformTC0 := by
  let C : ∀ n, Circuit Unbounded.extSignature n 1 :=
    fun n => Circuit.oneGate (σ := Unbounded.extSignature) (.gate n) id
  refine ⟨C, 1, fun n => n + 1, by fun_prop, directConnectionLanguage_oneGate_mem_DTIME,
    fun n => ?_⟩
  refine ⟨fun x => ?_, (Circuit.depth_oneGate _ _).le, by simp [C],
    (Circuit.fanInAtMost_oneGate _ _ _).mpr (Nat.le_succ n)⟩
  funext j
  rw [Language.slice_ofSlices]
  rfl

/-! ### Bottom-up polynomial-time evaluation (`DLOGTIMEUniformTC0 ⊆ P`) -/

/-- Unary parameters `(inputLen, bound)` threaded into the bottom-up gate-evaluation fold. -/
private structure TC0EvalParam where
  inputLen : ℕ
  bound : ℕ

private enc_structure encTC0EvalParam : TC0EvalParam where
  inputLen : encUnary,
  bound : encUnary

/-- Evaluate a single gate `g` from its already-computed prefix `vals` and DCL decider `decDCL`. -/
private def evalTC0GateBit (decDCL : TC0DCLQuery → Bool) (par : TC0EvalParam)
    (vals : List Bool) (g : ℕ) : Bool :=
  let hasEdge (j : ℕ) : Bool :=
    (List.range (par.inputLen + par.bound)).any fun u => decDCL ⟨2, par.inputLen, g, j, u⟩
  let trueEdge (j : ℕ) : Bool :=
    (List.range (par.inputLen + par.bound)).any fun u =>
      decDCL ⟨2, par.inputLen, g, j, u⟩ && vals.getD u false
  if decDCL ⟨1, par.inputLen, g, 0, 0⟩ then !trueEdge 0
  else if decDCL ⟨1, par.inputLen, g, 1, 0⟩ then
    (List.range par.bound).all fun j => !hasEdge j || trueEdge j
  else if decDCL ⟨1, par.inputLen, g, 2, 0⟩ then (List.range par.bound).any trueEdge
  else if decDCL ⟨1, par.inputLen, g, 3, 0⟩ then
    decide ((((List.range par.bound).filter hasEdge).length + 1) / 2 ≤
      ((List.range par.bound).filter trueEdge).length)
  else false

/-- One bottom-up gate evaluation step appending gate `g`'s output bit to `vals`. -/
private def evalTC0GateStep (decDCL : TC0DCLQuery → Bool) (par : TC0EvalParam)
    (vals : List Bool) (g : ℕ) : List Bool :=
  vals ++ [evalTC0GateBit decDCL par vals g]

private theorem length_foldl_evalTC0GateStep (decDCL : TC0DCLQuery → Bool) (par : TC0EvalParam)
    (l : List ℕ) (vals : List Bool) :
    (l.foldl (evalTC0GateStep decDCL par) vals).length = vals.length + l.length := by
  induction l generalizing vals with
  | nil => simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
  | cons g l ih => simp only [List.foldl_cons, ih, evalTC0GateStep, List.length_append,
      List.length_cons, List.length_nil]; omega

private theorem length_filter_range_eq_weight {B m : ℕ} (hm : m ≤ B) {p : ℕ → Bool}
    {q : Fin m → Bool} (hp : ∀ j < B, p j = true ↔ ∃ hj : j < m, q ⟨j, hj⟩ = true) :
    ((List.range B).filter p).length = BitString.weight q := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter p), BitString.weight,
    ← Finset.card_map Fin.valEmbedding]
  congr 1; ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  exact ⟨fun ⟨hB, hpj⟩ => let ⟨hj, hq⟩ := (hp j hB).mp hpj; ⟨⟨j, hj⟩, hq, rfl⟩,
    fun ⟨i, hq, hi⟩ => hi ▸ ⟨lt_of_lt_of_le i.isLt hm,
      (hp i.val (lt_of_lt_of_le i.isLt hm)).mpr ⟨i.isLt, hq⟩⟩⟩

private theorem evalTC0GateBit_eq_trace (C : ∀ n, Circuit Unbounded.extSignature n 1) {n B : ℕ}
    (hfan : (C n).FanInAtMost B) (decDCL : TC0DCLQuery → Bool)
    (hdec : ∀ q, q ∈ directConnectionLanguage C ↔ decDCL q = true)
    (x : BitString n) (vals : List Bool) (g : Fin (C n).size) (hgB : g.val < B)
    (hvals : ∀ w : Wire n (C n).size, w.toNat < n + g.val →
      vals.getD w.toNat false = (C n).program.trace (Unbounded.extInterpretation majority) x w) :
    evalTC0GateBit decDCL ⟨n, B⟩ vals g.val =
      (C n).program.trace (Unbounded.extInterpretation majority) x (.gate g) := by
  rw [Program.trace_gate]
  have hwire_lt (a : Fin ((C n).program.lines g).op.arity) :
      (((C n).program.lines g).wires a).toNat < n + g.val := by
    cases hwa : ((C n).program.lines g).wires a with
    | input i => simp only [Wire.toNat_input]; omega
    | gate j =>
      have := (C n).program.lt_of_lines_wires_eq_gate g a j hwa
      simp only [Wire.toNat_gate]; omega
  have har : ((C n).program.lines g).op.arity ≤ B := Program.fanInAtMost_iff.mp hfan g
  have hkind (c : ℕ) : decDCL ⟨1, n, g.val, c, 0⟩ = true ↔
      (TC0GateKind.ofExtOp ((C n).program.lines g).op).toNat = c := by
    simp only [← hdec, directConnectionLanguage, Set.mem_ofPred_eq, and_true]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨g.isLt, h⟩⟩
  have hedge (j u : ℕ) : decDCL ⟨2, n, g.val, j, u⟩ = true ↔
      ∃ hj : j < ((C n).program.lines g).op.arity,
        (((C n).program.lines g).wires ⟨j, hj⟩).toNat = u := by
    simp only [← hdec, directConnectionLanguage, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hj', hw'⟩ => ⟨hj', hw'⟩, fun ⟨hj', hw'⟩ => ⟨g.isLt, hj', hw'⟩⟩
  have hhas (j : ℕ) : ((List.range (n + B)).any fun u => decDCL ⟨2, n, g.val, j, u⟩) = true ↔
      j < ((C n).program.lines g).op.arity := by
    simp only [List.any_eq_true, List.mem_range, hedge]
    exact ⟨fun ⟨_, _, hj, _⟩ => hj, fun hj => ⟨_, by have := hwire_lt ⟨j, hj⟩; omega, hj, rfl⟩⟩
  have htrue (j : ℕ) : ((List.range (n + B)).any fun u =>
        decDCL ⟨2, n, g.val, j, u⟩ && vals.getD u false) = true ↔
      ∃ hj : j < ((C n).program.lines g).op.arity,
        (C n).program.trace (Unbounded.extInterpretation majority) x
          (((C n).program.lines g).wires ⟨j, hj⟩) = true := by
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, hedge]
    exact ⟨fun ⟨_, _, ⟨hj, hu⟩, hv⟩ => ⟨hj, (hvals _ (hwire_lt ⟨j, hj⟩)).symm.trans (hu ▸ hv)⟩,
      fun ⟨hj, hv⟩ => ⟨_, by have := hwire_lt ⟨j, hj⟩; omega, ⟨hj, rfl⟩,
        (hvals _ (hwire_lt ⟨j, hj⟩)).trans hv⟩⟩
  revert har hkind hhas htrue
  rcases (C n).program.lines g with ⟨op, wires⟩
  intro har hkind hhas htrue
  have hkindF {c : ℕ} (h : (TC0GateKind.ofExtOp op).toNat ≠ c) :
      decDCL ⟨1, n, g.val, c, 0⟩ = false := Bool.eq_false_iff.mpr fun ht => h ((hkind c).mp ht)
  dsimp only [evalTC0GateBit] at hkind hhas htrue har ⊢
  rcases op with (_ | m | m) | m
  · simp only [(hkind 0).mpr rfl, ↓reduceIte, Unbounded.extInterpretation_ac,
      Unbounded.interpretation_not]
    exact congrArg (!·) (Bool.eq_iff_iff.mpr ((htrue 0).trans
      ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨Nat.zero_lt_one, hv⟩⟩))
  · simp only [hkindF (by decide : 1 ≠ 0), (hkind 1).mpr rfl, Bool.false_eq_true, ↓reduceIte,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_and]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, htrue]
    exact ⟨fun hall a =>
        ((hall a.val (lt_of_lt_of_le a.isLt har)).resolve_left
          (not_not.mpr ((hhas a.val).mpr a.isLt))).2,
      fun hall j _ => if hj : j < m then Or.inr ⟨hj, hall ⟨j, hj⟩⟩ else Or.inl (mt (hhas j).mp hj)⟩
  · simp only [hkindF (by decide : 2 ≠ 0), hkindF (by decide : 2 ≠ 1), (hkind 2).mpr rfl,
      Bool.false_eq_true, ↓reduceIte, Unbounded.extInterpretation_ac, Unbounded.interpretation_or]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, List.any_eq_true, List.mem_range, htrue]
    exact ⟨fun ⟨j, _, hj', hv⟩ => ⟨⟨j, hj'⟩, hv⟩,
      fun ⟨a, ha⟩ => ⟨a.val, lt_of_lt_of_le a.isLt har, a.isLt, ha⟩⟩
  · simp only [hkindF (by decide : 3 ≠ 0), hkindF (by decide : 3 ≠ 1), hkindF (by decide : 3 ≠ 2),
      (hkind 3).mpr rfl, Bool.false_eq_true, ↓reduceIte, Unbounded.extInterpretation_gate,
      majority, threshold]
    have hcard := length_filter_range_eq_weight har (q := fun _ : Fin m => true)
      fun j _ => (hhas j).trans ⟨fun h => ⟨h, rfl⟩, fun ⟨h, _⟩ => h⟩
    have hwt := length_filter_range_eq_weight har (q := fun a : Fin m =>
      (C n).program.trace (Unbounded.extInterpretation majority) x (wires a)) fun j _ => htrue j
    rw [hcard, hwt, show BitString.weight (fun _ : Fin m => true) = m by
      simp only [BitString.weight, Finset.filter_true, Finset.card_univ, Fintype.card_fin]]

private theorem evalTC0GateStep_correct (C : ∀ n, Circuit Unbounded.extSignature n 1) {n B : ℕ}
    (hfan : (C n).FanInAtMost B) (decDCL : TC0DCLQuery → Bool)
    (hdec : ∀ q, q ∈ directConnectionLanguage C ↔ decDCL q = true)
    (x : List Bool) (hx : x.length = n) :
    ∀ k ≤ B, ∀ (w : Wire n (C n).size), w.toNat < n + k →
      ((List.range k).foldl (evalTC0GateStep decDCL ⟨n, B⟩) x).getD w.toNat false =
        (C n).program.trace (Unbounded.extInterpretation majority) (BitString.ofList n x) w := by
  intro k hk
  induction k with
  | zero =>
    intro w hw
    cases w with
    | input i => rfl
    | gate g => simp only [Wire.toNat_gate] at hw; omega
  | succ k ih =>
    intro w hw
    have hlen : ((List.range k).foldl (evalTC0GateStep decDCL ⟨n, B⟩) x).length = n + k := by
      rw [length_foldl_evalTC0GateStep, hx, List.length_range]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, evalTC0GateStep,
      List.getD_eq_getElem?_getD]
    by_cases hlt : w.toNat < n + k
    · rw [List.getElem?_append_left (by omega)]
      exact ih (Nat.le_of_succ_le hk) w hlt
    · cases w with
      | input i => simp only [Wire.toNat_input] at hlt; omega
      | gate g =>
        obtain ⟨gv, hgv⟩ := g
        simp only [Wire.toNat_gate] at hw hlt ⊢
        obtain rfl : gv = k := by omega
        rw [List.getElem?_append_right (by omega), show n + gv - _ = 0 by omega,
          List.getElem?_cons_zero, Option.getD_some]
        exact evalTC0GateBit_eq_trace C hfan decDCL hdec (BitString.ofList n x) _ ⟨gv, hgv⟩
          (Nat.lt_of_succ_le hk) fun w' hw' => ih (Nat.le_of_succ_le hk) w' hw'

/-- **`DLOGTIME`-uniform `TC⁰ ⊆ P`**: every `DLOGTIME`-uniform `TC⁰` circuit family can be
evaluated bottom-up in deterministic polynomial time by querying its direct connection language
in topological gate order. -/
theorem DLOGTIMEUniformTC0_subset_P : DLOGTIMEUniformTC0 ⊆ Complexity.P encBits := by
  rintro L ⟨C, d, s, hs, hDCL, hC⟩
  obtain ⟨decDCL, hdec_pt, hdec_spec⟩ := Complexity.mem_P_iff_exists_mem_DTIME.mpr
    ⟨1, by rwa [show (· ^ 1 : ℕ → ℕ) = id from funext pow_one]⟩
  obtain ⟨cs, ds, hcs⟩ := polynomiallyBounded_iff_le.mp hs
  let B : ℕ → ℕ := fun n => cs * (n + 1) ^ ds
  let evalAll : List Bool → List Bool := fun x =>
    (List.range (B x.length)).foldl (evalTC0GateStep decDCL ⟨x.length, B x.length⟩) x
  let evalOut : List Bool → Bool := fun x =>
    (List.range (x.length + B x.length)).any fun u =>
      decDCL ⟨0, x.length, u, 0, 0⟩ && (evalAll x).getD u false
  have hB_pt : ComputableInPolyTime B encUnary encUnary := by dsimp only [B]; fun_prop
  have hstep_pt : ComputableInPolyTime
      (fun p : (TC0EvalParam × List Bool) × ℕ => evalTC0GateStep decDCL p.1.1 p.1.2 p.2)
      (encProd (encProd encTC0EvalParam encBits) encUnary) encBits := by
    polytime [evalTC0GateStep, evalTC0GateBit]
  have hevalAll_pt : ComputableInPolyTime evalAll encBits encBits :=
    ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
      (encB := encBits) (encP := encTC0EvalParam)
      (par := fun x => ⟨x.length, B x.length⟩) (list := fun x => List.range (B x.length))
      (init := id) (step := evalTC0GateStep decDCL)
      (by polytime) (by polytime) (by polytime) hstep_pt
      (by polytime : ComputableInPolyTime (fun x : List Bool => x.length + B x.length)
        encBits encUnary).polyBounded
      fun x i hi => by
        simp only [List.length_range] at hi
        simp only [encBits_apply, id_eq, length_foldl_evalTC0GateStep, List.length_take,
          List.length_range]; omega
  refine ⟨evalOut, by polytime [evalOut], fun x => ?_⟩
  set n := x.length
  have hvals := evalTC0GateStep_correct C ((hC n).2.2.2.mono (hcs n)) decDCL hdec_spec x rfl
    (B n) le_rfl
  have hout_lt : ((C n).outputs 0).toNat < n + B n :=
    lt_of_lt_of_le ((C n).outputs 0).toNat_lt (Nat.add_le_add_left ((hC n).2.2.1.trans (hcs n)) n)
  have hout_val : evalOut x = (C n).eval (Unbounded.extInterpretation majority)
      (BitString.ofList n x) 0 := by
    rw [Bool.eq_iff_iff]
    simp only [evalOut, evalAll, List.any_eq_true, List.mem_range, Bool.and_eq_true, ← hdec_spec,
      directConnectionLanguage, Set.mem_ofPred_eq, and_true, Circuit.eval, Function.comp_apply]
    exact ⟨fun ⟨_, _, h1, h2⟩ => (hvals _ hout_lt).symm.trans (h1 ▸ h2),
      fun ht => ⟨_, hout_lt, rfl, (hvals _ hout_lt).trans ht⟩⟩
  rw [hout_val, congrFun ((hC n).1 (BitString.ofList n x)) 0, single, Language.slice_eq_true_iff,
    BitString.ofFn_ofList rfl]
  exact Iff.rfl

end Cslib.Circuits.Boolean
