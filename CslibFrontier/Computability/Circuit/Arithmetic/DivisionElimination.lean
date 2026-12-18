/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Encoding
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import CslibFrontier.Computability.Circuit.MapOp
public import Mathlib.Basic.Sign.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
import CslibFrontier.Computability.Circuit.Arithmetic.EncodingSize
import CslibFrontier.Computability.Circuit.Arithmetic.Homogenization
import CslibFrontier.Computability.Circuit.Arithmetic.IntBitSize
import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.CompositionLines
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Ring

/-!
# Arithmetic circuits with division and single-output division-elimination steps

This module defines commutative arithmetic circuits with binary division gates
(`Cslib.Circuits.ArithDivOp`, `Cslib.Circuits.arithDivSignature`), their formal rational-function
semantics in `FractionRing (MvPolynomial (Fin n) F)`, their binary encoding
(`Cslib.Circuits.ArithDivOp.encoding`, `Cslib.Circuits.encRatDivArithCircuit`), and the class
`Cslib.Circuits.Arithmetic.VPDiv`, together with intermediate single-output, total-gate
division-elimination steps after [Strassen1973b] (not the full cited multi-output, nonscalar-cost
result of [Strassen1973b], and keeping #16470 and #891 open):

1. **Numerator–denominator (single-division) simulation** (`Circuit.exists_numDen`,
   `Circuit.exists_intNumDen_of_ratDiv`). Every division-valid circuit `c` of `s` gates over a
   field `F` is simulated by a division-free two-output circuit `(N, D)` of size at most
   `4 * s + 1` with `D ≠ 0`, `N / D = c.rationalFunction 0`, and `N.totalDegree, D.totalDegree ≤
   2 ^ s`. Over `ℚ`, clearing each constant gate `q` into `(q.num, q.den)` yields division-free
   integer circuits `N, D` of size at most `4 * s + 1`, degree at most `2 ^ s`, and encoded code
   length at most `512 * (L + 1) ^ 2` where `L = (encRatDivArithCircuit 1 ⟨n, c⟩).length` (no
   exponential constant-bit-length blowup).
2. **Single-output division-elimination steps** (`Circuit.exists_divFree_of_numDen_eval_ne_zero`,
   `Circuit.exists_divFree_of_finset`, `Circuit.exists_divFree_of_fintype`,
   `Circuit.exists_divFree_of_infinite`). Suppose `c : Circuit (arithDivSignature F) n 1` is
   division-valid and computes a polynomial `P : MvPolynomial (Fin n) F` of total degree at most
   `d`. Given a point `a : Fin n → F` with `D(a) ≠ 0` (obtained via Schwartz–Zippel from any
   `S : Finset F` with `2 ^ c.size < S.card`, in particular over any infinite field `F` or any
   finite field with `2 ^ c.size < Fintype.card F`), we:
   * shift only the coordinates in `nd.inputSupport` (at most `nd.size + 2` variables, using
     `2` gates per active variable and `0`-gate wirings elsewhere) so `D(X + a')` has nonzero
     constant term `D(a) ≠ 0`;
   * apply simultaneous homogenization (`Circuit.exists_homogeneousComponents`) to obtain the
     homogeneous components of degrees `0, …, d` of `N(X + a')` and `D(X + a')`;
   * recover and sum the homogeneous components `q_0, …, q_d` of `P(X + a')` by triangular
     back-substitution `q_e = D(a)⁻¹ * (N_e - ∑_{j < e} D_{e - j} * q_j)` (synthesized in
     `≤ 7 * (d + 1) ^ 2` gates, valid in every characteristic and for `d = 0` and `n = 0`), and
     shift back by `-a'`.
   The resulting division-free circuit `c' : Circuit (arithSignature F) n 1` computes `P` formally
   and has gate count at most `76 * (c.size + 1) * (d + 1) ^ 2` — `O((s + 1) * (d + 1) ^ 2)`,
   independent of the ambient number of variables `n`.
3. **Infinite-field `VPDiv = VP` step** (`VPDiv_eq_VP`): over every infinite field `F` (in
   particular every field of characteristic zero, such as `ℚ`), `VPDiv F = VP F`. Finite-field
   `VPDiv F = VP F` is outside this theorem.

## Conventions and scope

* As in `arithSignature`, there is no primitive subtraction gate (`a - b` is `a + (-1) * b`), and
  every gate—including constants—counts toward `Circuit.size`.
* `Circuit.IsDivisionValid` requires **every** division gate of `c.program` (including any
  unreachable gate) to have a formally nonzero denominator in
  `FractionRing (MvPolynomial (Fin n) F)`, so semantics never depend on Mathlib's totalized
  `x / 0 = 0`. A formally nonzero denominator may still vanish at individual points of `F ^ n`
  (including the origin).
* **Single-output, total-gate, and field-size scope.** `Circuit.exists_numDen`,
  `Circuit.exists_intNumDen_of_ratDiv`, and `Circuit.exists_divFree_*` treat single-output (`m = 1`)
  circuits and bound total gate count (`O((s + 1) * (d + 1) ^ 2)`, counting constants, additions,
  and multiplications as unit-cost gates), rather than multi-output or nonscalar-cost elimination.
  `VPDiv_eq_VP` assumes `[Infinite F]`; finite-field `VPDiv F = VP F` is not proved here.
* This elimination step introduces the scalar constant `D(a)⁻¹ ∈ F` (and the shift coordinates
  `a i`), so over `ℚ` it preserves polynomial *gate count* (`VPDiv ℚ = VP ℚ`), not necessarily
  polynomial *bit length* of constants (`D(a)` can have exponentially many bits in `c.size`). For
  bit-size-preserving applications over `ℚ`, use `Circuit.exists_intNumDen_of_ratDiv` (which keeps
  constants bounded in `L`) or apply `Circuit.exists_divFree_of_numDen_eval_ne_zero` over a finite
  field `ZMod p`.
* This module does not import any `Circuit/Arithmetic/Separation/*` module.

## Main definitions

* `Cslib.Circuits.ArithDivOp`, `Cslib.Circuits.ArithDivOp.arity`,
  `Cslib.Circuits.arithDivSignature`: the arithmetic basis with binary division.
* `Cslib.Circuits.arithDivInterpretationWith`: interpretation of `arithDivSignature` into a carrier
  with addition, multiplication, and division.
* `Cslib.Circuits.ArithDivOp.ofArith`: embedding of `arithSignature` into `arithDivSignature`.
* `Cslib.Circuits.ArithDivOp.map`: relabeling constant symbols in `arithDivSignature`.
* `Cslib.Circuits.ArithDivOp.equivSum`, `Cslib.Circuits.ArithDivOp.encoding`,
  `Cslib.Circuits.encRatDivArithCircuit`: tagged binary encoding extending `ArithOp.encoding`.
* `Cslib.Circuits.arithDivRatInterpretation`, `Cslib.Circuits.ratVar`,
  `Cslib.Circuits.Circuit.rationalFunction`: formal rational-function semantics in
  `FractionRing (MvPolynomial (Fin n) F)`.
* `Cslib.Circuits.Program.IsDivisionValid`, `Cslib.Circuits.Circuit.IsDivisionValid`: formal
  non-vanishing of every division gate's denominator.
* `Cslib.Circuits.Arithmetic.VPDiv`: p-families computed by polynomial-size division-valid
  arithmetic circuits with division.

## Main results

* `Cslib.Circuits.Program.isDivisionValid_gate_iff`: appending a gate preserves division validity
  iff a division gate has a formally nonzero denominator.
* `Cslib.Circuits.Program.isDivisionValid_append`: continuing a program preserves division validity
  iff every appended division gate has a formally nonzero denominator under the feed trace.
* `Cslib.Circuits.Circuit.exists_signRatDivCircuit`,
  `Cslib.Circuits.Circuit.length_encRatDiv_mapOp_sign_le`: single-circuit equivalence between
  bounded bit size with division and circuit size with constants `{0, 1, -1}` (`SignType`).
* `Cslib.Circuits.Circuit.isDivisionValid_mapOp_ofArith`,
  `Cslib.Circuits.Circuit.rationalFunction_mapOp_ofArith`: division-free circuits embed faithfully.
* `Cslib.Circuits.Circuit.exists_numDen`: single-division `(N, D)` simulation over any field `F`
  with size `≤ 4 * c.size + 1` and degree `≤ 2 ^ c.size`.
* `Cslib.Circuits.Circuit.exists_intNumDen_of_ratDiv`: denominator-clearing `(N, D)` simulation of
  a rational circuit with division by integer circuits of size `≤ 4 * c.size + 1`, degree
  `≤ 2 ^ c.size`, and encoded code length `≤ 512 * (L + 1) ^ 2`.
* `Cslib.Circuits.Circuit.exists_divFree_of_numDen_eval_ne_zero`: division elimination from a
  single `(N, D)` pair and a non-root `a` of `D`, of size `≤ (19 * nd.size + 24) * (d + 1) ^ 2`.
* `Cslib.Circuits.Circuit.exists_divFree_of_finset`,
  `Cslib.Circuits.Circuit.exists_divFree_of_fintype`,
  `Cslib.Circuits.Circuit.exists_divFree_of_infinite`: single-output (`m = 1`), total-gate
  division-elimination steps after [Strassen1973b], with gate count
  `≤ 76 * (c.size + 1) * (d + 1) ^ 2` (independent of `n`).
* `Cslib.Circuits.Arithmetic.VPDiv_eq_VP`: intermediate step after [Strassen1973b] giving
  `VPDiv F = VP F` over every infinite field `F` (`[Infinite F]`).

## References

* [V. Strassen, *Vermeidung von Divisionen*][Strassen1973b] (explicit constant factors here count
  constants, additions, and multiplications as unit-cost gates)
-/

public section

namespace Cslib.Circuits

open MvPolynomial Turing.MultiTapeTM

universe u v

/-! ### The arithmetic signature with division -/

/-- The operations of the arithmetic basis with division: binary addition, multiplication, and
division, plus a nullary constant gate for each element of `F`. -/
inductive ArithDivOp (F : Type u) : Type u
  /-- Addition. -/
  | add
  /-- Multiplication. -/
  | mul
  /-- Division (first argument divided by second argument). -/
  | div
  /-- A constant. -/
  | const (c : F)

/-- The arity of an `ArithDivOp`: two for addition, multiplication, and division; zero for a
constant. -/
abbrev ArithDivOp.arity (F : Type u) : ArithDivOp F → ℕ
  | .add | .mul | .div => 2
  | .const _ => 0

/-- The arithmetic signature with division over `F`. -/
abbrev arithDivSignature (F : Type u) : Signature.{u} where
  Op := ArithDivOp F
  Arity := ArithDivOp.arity F

/-- Interpret `arithDivSignature F` in a carrier `R` with addition, multiplication, and division,
mapping constant symbols by `constant`. -/
@[expose] def arithDivInterpretationWith (F : Type u) {R : Type*} [Add R] [Mul R] [Div R]
    (constant : F → R) : Interpretation (arithDivSignature F) R
  | .add, x => x 0 + x 1
  | .mul, x => x 0 * x 1
  | .div, x => x 0 / x 1
  | .const c, _ => constant c

/-- Evaluating `.add` under `arithDivInterpretationWith` adds the two arguments. -/
@[simp] theorem arithDivInterpretationWith_add {F : Type u} {R : Type*} [Add R] [Mul R] [Div R]
    (constant : F → R) (x : Fin 2 → R) :
    arithDivInterpretationWith F constant .add x = x 0 + x 1 := rfl

/-- Evaluating `.mul` under `arithDivInterpretationWith` multiplies the two arguments. -/
@[simp] theorem arithDivInterpretationWith_mul {F : Type u} {R : Type*} [Add R] [Mul R] [Div R]
    (constant : F → R) (x : Fin 2 → R) :
    arithDivInterpretationWith F constant .mul x = x 0 * x 1 := rfl

/-- Evaluating `.div` under `arithDivInterpretationWith` divides the first argument by the
second. -/
@[simp] theorem arithDivInterpretationWith_div {F : Type u} {R : Type*} [Add R] [Mul R] [Div R]
    (constant : F → R) (x : Fin 2 → R) :
    arithDivInterpretationWith F constant .div x = x 0 / x 1 := rfl

/-- Evaluating `.const c` under `arithDivInterpretationWith` applies `constant` to `c`. -/
@[simp] theorem arithDivInterpretationWith_const {F : Type u} {R : Type*} [Add R] [Mul R] [Div R]
    (constant : F → R) (c : F) (x : Fin 0 → R) :
    arithDivInterpretationWith F constant (.const c) x = constant c := rfl

/-- Embed the division-free arithmetic signature into `arithDivSignature F`. -/
@[expose] def ArithDivOp.ofArith {F : Type u} : (arithSignature F).Hom (arithDivSignature F) where
  toFun
    | .add => .add
    | .mul => .mul
    | .const c => .const c
  arity_eq op := by cases op <;> rfl

/-- `ArithDivOp.ofArith` preserves arithmetic interpretations into any carrier with division. -/
instance ArithDivOp.ofArith_preserves {F : Type u} {R : Type*} [Add R] [Mul R] [Div R]
    (constant : F → R) :
    (ArithDivOp.ofArith (F := F)).Preserves (arithInterpretationWith F constant)
      (arithDivInterpretationWith F constant) :=
  ⟨fun op _ => by cases op <;> rfl⟩

/-- Map the constant symbols of `arithDivSignature F` along `f : F → L`. -/
@[expose] def ArithDivOp.map {F : Type u} {L : Type v} (f : F → L) :
    (arithDivSignature F).Hom (arithDivSignature L) where
  toFun
    | .add => .add
    | .mul => .mul
    | .div => .div
    | .const a => .const (f a)
  arity_eq op := by cases op <;> rfl

/-- Mapping constant symbols twice is mapping them along the composite. -/
theorem ArithDivOp.map_comp {F : Type u} {L : Type v} {M : Type*} (f : F → L) (f' : L → M) :
    (ArithDivOp.map f').comp (ArithDivOp.map f) = ArithDivOp.map (f' ∘ f) :=
  Signature.Hom.ext fun op => by cases op <;> rfl

/-- Mapping constant symbols along `f` and interpreting them by `constant` means interpreting
them by `constant ∘ f`. -/
instance ArithDivOp.map_preserves {F : Type u} {L : Type v} {R : Type*} [Add R] [Mul R] [Div R]
    (f : F → L) (constant : L → R) :
    (ArithDivOp.map f).Preserves (arithDivInterpretationWith F (constant ∘ f))
      (arithDivInterpretationWith L constant) :=
  ⟨fun op _ => by cases op <;> rfl⟩

/-- `ArithDivOp F` is `Unit ⊕ ArithOp F`, tagging `.div` on the left and division-free operations
on the right. -/
@[expose] def ArithDivOp.equivSum {F : Type u} : ArithDivOp F ≃ Unit ⊕ ArithOp F where
  toFun
    | .div => .inl ()
    | .add => .inr .add
    | .mul => .inr .mul
    | .const c => .inr (.const c)
  invFun
    | .inl () => .div
    | .inr .add => .add
    | .inr .mul => .mul
    | .inr (.const c) => .const c
  left_inv op := by cases op <;> rfl
  right_inv s := by rcases s with ⟨⟩ | (_ | _ | _) <;> rfl

/-- Tagged binary encoding of `ArithDivOp F`: a leading `false` bit for `.div`, and `true` followed
by `ArithOp.encoding eF` for division-free operations. -/
@[expose] def ArithDivOp.encoding {F : Type u} (eF : F ↪ List Bool) :
    ArithDivOp F ↪ List Bool :=
  ArithDivOp.equivSum.toEmbedding.trans (encSum encUnit (ArithOp.encoding eF))

/-- Binary encoding of rational arithmetic circuits with division and `m` outputs: the input count
in unary, followed by the circuit's code with constants encoded in binary via `encRat`. -/
abbrev encRatDivArithCircuit (m : ℕ) :
    (Σ n, Circuit (arithDivSignature ℚ) n m) ↪ List Bool :=
  Circuit.encCircuit (ArithDivOp.encoding encRat) m

/-! ### Formal rational-function semantics and division validity -/

section Semantics

variable {F : Type u} [Field F] {n m g : ℕ}

/-- The formal rational-function interpretation of `arithDivSignature F` in
`FractionRing (MvPolynomial (Fin n) F)`. -/
@[expose] noncomputable def arithDivRatInterpretation (F : Type u) [Field F] (n : ℕ) :
    Interpretation (arithDivSignature F) (FractionRing (MvPolynomial (Fin n) F)) :=
  arithDivInterpretationWith F fun a =>
    algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) (C a)

/-- The `i`-th variable embedded in `FractionRing (MvPolynomial (Fin n) F)`. -/
@[expose] noncomputable def ratVar (F : Type u) [Field F] (n : ℕ) (i : Fin n) :
    FractionRing (MvPolynomial (Fin n) F) :=
  algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) (X i)

/-- The formal rational function computed at output `j` of a circuit with division over `F`, in
`FractionRing (MvPolynomial (Fin n) F)`. -/
@[expose] noncomputable def Circuit.rationalFunction (c : Circuit (arithDivSignature F) n m)
    (j : Fin m) : FractionRing (MvPolynomial (Fin n) F) :=
  c.eval (arithDivRatInterpretation F n) (ratVar F n) j

/-- A program over `arithDivSignature F` is *division-valid* when every division gate (including
any unreachable gate) has a formally nonzero denominator in
`FractionRing (MvPolynomial (Fin n) F)`. -/
@[expose] def Program.IsDivisionValid (p : Program (arithDivSignature F) n g) : Prop :=
  ∀ (k : Fin g) (ws : Fin 2 → Wire n g),
    p.lines k = ⟨.div, ws⟩ →
      p.trace (arithDivRatInterpretation F n) (ratVar F n) (ws 1) ≠ 0

/-- A circuit over `arithDivSignature F` is *division-valid* when its program is division-valid. -/
@[expose] def Circuit.IsDivisionValid (c : Circuit (arithDivSignature F) n m) : Prop :=
  c.program.IsDivisionValid

/-- Appending `line` to `p` is division-valid iff `p` is division-valid and, whenever `line` is a
division gate, its second operand evaluates to a formally nonzero rational function. -/
theorem Program.isDivisionValid_gate_iff (p : Program (arithDivSignature F) n g)
    (line : Line (arithDivSignature F) n g) :
    (p.gate line).IsDivisionValid ↔
      p.IsDivisionValid ∧
        ∀ ws : Fin 2 → Wire n g, line = ⟨.div, ws⟩ →
          p.trace (arithDivRatInterpretation F n) (ratVar F n) (ws 1) ≠ 0 := by
  constructor
  · intro h
    refine ⟨fun k ws hk => ?_, fun ws hl => ?_⟩
    · have h' := h k.castSucc (fun s => (ws s).castSucc) (by
        rw [Program.lines_gate_castSucc, hk]; rfl)
      rwa [Program.trace_gate_castSucc] at h'
    · have h' := h (Fin.last g) (fun s => (ws s).castSucc) (by
        rw [Program.lines_gate_last, hl]; rfl)
      rwa [Program.trace_gate_castSucc] at h'
  · rintro ⟨hp, hl⟩ k ws hk
    refine Fin.lastCases (fun hk => ?_) (fun j hk => ?_) k hk
    · rw [Program.lines_gate_last] at hk
      rcases line with ⟨op, ws'⟩
      cases op with
      | add | mul | const _ => cases hk
      | div =>
        have hws : ws = fun s => (ws' s).castSucc := by
          cases hk; rfl
        rw [hws, Program.trace_gate_castSucc]
        exact hl ws' rfl
    · rw [Program.lines_gate_castSucc] at hk
      rcases hlj : p.lines j with ⟨op, ws'⟩
      rw [hlj] at hk
      cases op with
      | add | mul | const _ => cases hk
      | div =>
        have hws : ws = fun s => (ws' s).castSucc := by
          cases hk; rfl
        rw [hws, Program.trace_gate_castSucc]
        exact hp j ws' hlj

/-- Appending `q` to `p` along `feed` is division-valid iff `p` is division-valid and every
division gate of `q`, traced on the feed values, has a formally nonzero denominator. -/
theorem Program.isDivisionValid_append {k g₂ : ℕ} (p : Program (arithDivSignature F) n g)
    (feed : Fin k → Wire n g) (q : Program (arithDivSignature F) k g₂) :
    (p.append feed q).IsDivisionValid ↔
      p.IsDivisionValid ∧
        ∀ (j : Fin g₂) (ws : Fin 2 → Wire k g₂), q.lines j = ⟨.div, ws⟩ →
          q.trace (arithDivRatInterpretation F n)
            (fun s => p.trace (arithDivRatInterpretation F n) (ratVar F n) (feed s))
            (ws 1) ≠ 0 := by
  induction q with
  | empty => exact ⟨fun hp => ⟨hp, fun j => j.elim0⟩, fun h => h.1⟩
  | @gate g₂ q line ih =>
    rw [Program.append, Program.isDivisionValid_gate_iff, ih, and_assoc]
    refine and_congr_right fun _ => ⟨fun ⟨hq, hl⟩ j ws hj => ?_, fun h => ⟨?_, ?_⟩⟩
    · refine Fin.lastCases (fun hj => ?_) (fun j' hj => ?_) j hj
      · rw [Program.lines_gate_last] at hj
        rcases line with ⟨op, ws'⟩
        cases op with
        | add | mul | const _ => cases hj
        | div =>
          have hws : ws = fun s => (ws' s).castSucc := by
            cases hj
            rfl
          rw [hws, Program.trace_gate_castSucc, ← Program.trace_append_appendedWire]
          exact hl (fun s => Program.appendedWire feed (ws' s)) rfl
      · rw [Program.lines_gate_castSucc] at hj
        rcases hlj : q.lines j' with ⟨op, ws'⟩
        rw [hlj] at hj
        cases op with
        | add | mul | const _ => cases hj
        | div =>
          have hws : ws = fun s => (ws' s).castSucc := by
            cases hj
            rfl
          rw [hws, Program.trace_gate_castSucc]
          exact hq j' ws' hlj
    · intro j ws hj
      have h' := h j.castSucc (fun s => (ws s).castSucc) (by
        rw [Program.lines_gate_castSucc, hj]
        rfl)
      rwa [Program.trace_gate_castSucc] at h'
    · intro ws hl
      rcases line with ⟨op, ws'⟩
      cases op with
      | add | mul | const _ => cases hl
      | div =>
        have hws : ws = fun s => Program.appendedWire feed (ws' s) := by
          cases hl
          rfl
        rw [hws, Program.trace_append_appendedWire]
        have h' := h (Fin.last g₂) (fun s => (ws' s).castSucc) (by
          rw [Program.lines_gate_last]
          rfl)
        rwa [Program.trace_gate_castSucc] at h'

/-- Every division-free arithmetic circuit, embedded via `ArithDivOp.ofArith`, is
division-valid. -/
theorem Circuit.isDivisionValid_mapOp_ofArith (c : Circuit (arithSignature F) n m) :
    (c.mapOp ArithDivOp.ofArith).IsDivisionValid := by
  intro k ws hk
  let k' : Fin c.size := k
  have hop : ((c.program.mapOp ArithDivOp.ofArith).lines k').op = .div := congrArg Line.op hk
  rw [Program.lines_mapOp] at hop
  cases h : (c.program.lines k').op <;> simp [ArithDivOp.ofArith, h] at hop

/-- Embedding a division-free circuit via `ArithDivOp.ofArith` computes the image of its formal
polynomial in `FractionRing (MvPolynomial (Fin n) F)`. -/
theorem Circuit.rationalFunction_mapOp_ofArith (c : Circuit (arithSignature F) n m) (j : Fin m) :
    (c.mapOp ArithDivOp.ofArith).rationalFunction j =
      algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
        (c.polynomial j) := by
  let alg := algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
  change (c.mapOp ArithDivOp.ofArith).eval
    (arithDivInterpretationWith F (alg ∘ C)) (alg ∘ X) j = alg (c.polynomial j)
  rw [Circuit.eval_mapOp (I := arithInterpretationWith F (alg ∘ C)), Circuit.polynomial,
    Circuit.map_eval_arith]

end Semantics

/-! ### Numerator–denominator (single-division) simulation -/

section NumDen

private def allConsts {R : Type*} (P : R → Prop) {n g : ℕ}
    (q : Program (arithSignature R) n g) : Prop :=
  ∀ (k : Fin g) (r : R), (q.lines k).op = .const r → P r

private theorem allConsts_gate {R : Type*} {P : R → Prop} {n g : ℕ}
    {q : Program (arithSignature R) n g} (hq : allConsts P q)
    {line : Line (arithSignature R) n g} (hl : ∀ r, line.op = .const r → P r) :
    allConsts P (q.gate line) := by
  intro k r hk
  refine Fin.lastCases (fun hk => ?_) (fun j hk => ?_) k hk
  · rw [Program.lines_gate_last, Line.mapWires_op] at hk
    exact hl r hk
  · rw [Program.lines_gate_castSucc, Line.mapWires_op] at hk
    exact hq j r hk

private theorem allConsts_append {R : Type*} {P : R → Prop} {n m g t : ℕ}
    {q : Program (arithSignature R) n g} (hq : allConsts P q) (feed : Fin m → Wire n g)
    {b : Program (arithSignature R) m t} (hb : allConsts P b) :
    allConsts P (q.append feed b) := by
  induction b with
  | empty => exact hq
  | gate b line ih =>
    have hb' : allConsts P b := fun k r hk =>
      hb k.castSucc r (by rw [Program.lines_gate_castSucc, Line.mapWires_op]; exact hk)
    have hl : ∀ r, line.op = .const r → P r := fun r hr =>
      hb (Fin.last _) r (by rw [Program.lines_gate_last, Line.mapWires_op]; exact hr)
    exact allConsts_gate (ih hb') fun r hr => hl r (by simpa [Line.mapWires_op] using hr)

/-- Gadget computing `(n₀ * d₁ + n₁ * d₀, d₀ * d₁)` from `(n₀, d₀, n₁, d₁)` in 4 gates. -/
private def addPairBlock (R : Type*) : Circuit (arithSignature R) 4 2 :=
  let p1 := (Program.empty : Program (arithSignature R) 4 0).gate
    ⟨.mul, ![.input 0, .input 3]⟩
  let p2 := p1.gate ⟨.mul, ![.input 2, .input 1]⟩
  let p3 := p2.gate ⟨.add, ![.gate 0, .gate 1]⟩
  let p4 := p3.gate ⟨.mul, ![.input 1, .input 3]⟩
  ⟨p4, ![.gate 2, .gate 3]⟩

/-- Gadget computing `(v i₀ * v i₁, v j₀ * v j₁)` from 4 inputs in 2 gates (covers both `mul` and
`div`). -/
private def mulPairBlock (R : Type*) (i₀ i₁ j₀ j₁ : Fin 4) : Circuit (arithSignature R) 4 2 :=
  let p1 := (Program.empty : Program (arithSignature R) 4 0).gate
    ⟨.mul, ![.input i₀, .input i₁]⟩
  let p2 := p1.gate ⟨.mul, ![.input j₀, .input j₁]⟩
  ⟨p2, ![.gate 0, .gate 1]⟩

/-- Gadget computing `(const a, const b)` in 2 gates. -/
private def constPairBlock {R : Type*} (a b : R) : Circuit (arithSignature R) 0 2 :=
  let p1 := (Program.empty : Program (arithSignature R) 0 0).gate ⟨.const a, Fin.elim0⟩
  let p2 := p1.gate ⟨.const b, Fin.elim0⟩
  ⟨p2, ![.gate 0, .gate 1]⟩

private theorem allConsts_addPairBlock {R : Type*} (P : R → Prop) :
    allConsts P (addPairBlock R).program :=
  allConsts_gate (allConsts_gate (allConsts_gate (allConsts_gate (fun k => k.elim0)
    (by rintro _ ⟨⟩)) (by rintro _ ⟨⟩)) (by rintro _ ⟨⟩)) (by rintro _ ⟨⟩)

private theorem allConsts_mulPairBlock {R : Type*} (P : R → Prop) (i₀ i₁ j₀ j₁ : Fin 4) :
    allConsts P (mulPairBlock R i₀ i₁ j₀ j₁).program :=
  allConsts_gate (allConsts_gate (fun k => k.elim0) (by rintro _ ⟨⟩)) (by rintro _ ⟨⟩)

private theorem allConsts_constPairBlock {R : Type*} {P : R → Prop} {a b : R}
    (ha : P a) (hb : P b) : allConsts P (constPairBlock a b).program :=
  allConsts_gate (allConsts_gate (fun k => k.elim0)
    (fun r hr => by cases hr; exact ha)) (fun r hr => by cases hr; exact hb)

private theorem eval_addPairBlock {R A : Type*} [Add A] [Mul A] (c : R → A) (v : Fin 4 → A) :
    (addPairBlock R).eval (arithInterpretationWith R c) v 0 = v 0 * v 3 + v 2 * v 1 ∧
    (addPairBlock R).eval (arithInterpretationWith R c) v 1 = v 1 * v 3 := by
  have h2 : (Wire.gate (2 : Fin 4) : Wire 4 4) = (Wire.gate (Fin.last 2)).castSucc := rfl
  have h3 : (Wire.gate (3 : Fin 4) : Wire 4 4) = .gate (Fin.last 3) := rfl
  have h0 : (Wire.gate (0 : Fin 2) : Wire 4 2) = (Wire.gate (Fin.last 0)).castSucc := rfl
  have h1 : (Wire.gate (1 : Fin 2) : Wire 4 2) = .gate (Fin.last 1) := rfl
  constructor
  · simp only [addPairBlock, Circuit.eval, Function.comp_apply, Matrix.cons_val, h2, h0, h1,
      Program.trace_gate_castSucc, Program.trace_gate_last, arithInterpretationWith_add,
      arithInterpretationWith_mul, Program.trace_input]
  · simp only [addPairBlock, Circuit.eval, Function.comp_apply, Matrix.cons_val, h3,
      Program.trace_gate_last, arithInterpretationWith_mul, Program.trace_input]

private theorem eval_mulPairBlock {R A : Type*} [Add A] [Mul A] (c : R → A)
    (i₀ i₁ j₀ j₁ : Fin 4) (v : Fin 4 → A) :
    (mulPairBlock R i₀ i₁ j₀ j₁).eval (arithInterpretationWith R c) v 0 = v i₀ * v i₁ ∧
    (mulPairBlock R i₀ i₁ j₀ j₁).eval (arithInterpretationWith R c) v 1 = v j₀ * v j₁ := by
  have h0 : (Wire.gate (0 : Fin 2) : Wire 4 2) = (Wire.gate (Fin.last 0)).castSucc := rfl
  have h1 : (Wire.gate (1 : Fin 2) : Wire 4 2) = .gate (Fin.last 1) := rfl
  constructor
  · simp only [mulPairBlock, Circuit.eval, Function.comp_apply, Matrix.cons_val, h0,
      Program.trace_gate_castSucc, Program.trace_gate_last, arithInterpretationWith_mul,
      Program.trace_input]
  · simp only [mulPairBlock, Circuit.eval, Function.comp_apply, Matrix.cons_val, h1,
      Program.trace_gate_last, arithInterpretationWith_mul, Program.trace_input]

private theorem eval_constPairBlock {R A : Type*} [Add A] [Mul A] (c : R → A) (a b : R)
    (v : Fin 0 → A) :
    (constPairBlock a b).eval (arithInterpretationWith R c) v 0 = c a ∧
    (constPairBlock a b).eval (arithInterpretationWith R c) v 1 = c b := by
  have h0 : (Wire.gate (0 : Fin 2) : Wire 0 2) = (Wire.gate (Fin.last 0)).castSucc := rfl
  have h1 : (Wire.gate (1 : Fin 2) : Wire 0 2) = .gate (Fin.last 1) := rfl
  constructor
  · simp only [constPairBlock, Circuit.eval, Function.comp_apply, Matrix.cons_val, h0,
      Program.trace_gate_castSucc, Program.trace_gate_last, arithInterpretationWith_const]
  · simp only [constPairBlock, Circuit.eval, Function.comp_apply, Matrix.cons_val, h1,
      Program.trace_gate_last, arithInterpretationWith_const]

/-- Invariant satisfied by a numerator–denominator wire pair `(N, D)` representing `val` at
program length `g`. -/
private def NumDenSpec {R F : Type*} [CommRing R] [Field F] {n : ℕ}
    (φ : MvPolynomial (Fin n) R →+* FractionRing (MvPolynomial (Fin n) F))
    (g : ℕ) (N D : MvPolynomial (Fin n) R) (val : FractionRing (MvPolynomial (Fin n) F)) : Prop :=
  φ D ≠ 0 ∧ φ N / φ D = val ∧ N.totalDegree ≤ 2 ^ g ∧ D.totalDegree ≤ 2 ^ g

private theorem NumDenSpec.mono {R F : Type*} [CommRing R] [Field F] {n g : ℕ}
    {φ : MvPolynomial (Fin n) R →+* FractionRing (MvPolynomial (Fin n) F)}
    {N D : MvPolynomial (Fin n) R} {val : FractionRing (MvPolynomial (Fin n) F)}
    (h : NumDenSpec φ g N D val) : NumDenSpec φ (g + 1) N D val := by
  obtain ⟨hd, hrat, hdn, hdd⟩ := h
  have hle : 2 ^ g ≤ 2 ^ (g + 1) := Nat.pow_le_pow_right two_pos (Nat.le_succ g)
  exact ⟨hd, hrat, hdn.trans hle, hdd.trans hle⟩

private theorem totalDegree_mul_le_two_pow_succ {R : Type*} [CommSemiring R] {n g : ℕ}
    {A B : MvPolynomial (Fin n) R} (hA : A.totalDegree ≤ 2 ^ g) (hB : B.totalDegree ≤ 2 ^ g) :
    (A * B).totalDegree ≤ 2 ^ (g + 1) :=
  (totalDegree_mul A B).trans (by rw [pow_succ]; omega)

private theorem numDenSpec_mulPair {R F : Type*} [CommRing R] [Field F] {n g : ℕ}
    {φ : MvPolynomial (Fin n) R →+* FractionRing (MvPolynomial (Fin n) F)}
    {v : Fin 4 → MvPolynomial (Fin n) R} (i₀ i₁ j₀ j₁ : Fin 4)
    {val : FractionRing (MvPolynomial (Fin n) F)}
    (hd0 : φ (v j₀) ≠ 0) (hd1 : φ (v j₁) ≠ 0)
    (hdeg : ∀ i, (v i).totalDegree ≤ 2 ^ g)
    (hval : φ (v i₀) * φ (v i₁) / (φ (v j₀) * φ (v j₁)) = val) :
    NumDenSpec φ (g + 1)
      ((mulPairBlock R i₀ i₁ j₀ j₁).eval (arithInterpretationWith R C) v 0)
      ((mulPairBlock R i₀ i₁ j₀ j₁).eval (arithInterpretationWith R C) v 1) val := by
  obtain ⟨he0, he1⟩ := eval_mulPairBlock (C : R → _) i₀ i₁ j₀ j₁ v
  rw [he0, he1]
  exact ⟨by rw [map_mul]; exact mul_ne_zero hd0 hd1, by rw [map_mul, map_mul, hval],
    totalDegree_mul_le_two_pow_succ (hdeg i₀) (hdeg i₁),
    totalDegree_mul_le_two_pow_succ (hdeg j₀) (hdeg j₁)⟩

/-- Single-step extension of a numerator–denominator program by a 2-output gadget of size `≤ 4`. -/
private theorem exists_numDen_step {R F : Type*} [CommRing R] [Field F] {n g g' : ℕ}
    (ι : R →+* F) (cst : F → R × R)
    (hcst : ∀ a, ι (cst a).2 ≠ 0 ∧ ι (cst a).1 / ι (cst a).2 = a)
    {P : R → Prop} {q : Program (arithSignature R) n g'}
    (nw dw : Wire n g → Wire n g')
    (tr : Wire n g → FractionRing (MvPolynomial (Fin n) F))
    (hspec : ∀ w, NumDenSpec
      ((algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))).comp
        (MvPolynomial.map ι)) g
      (q.trace (arithInterpretationWith R C) X (nw w))
      (q.trace (arithInterpretationWith R C) X (dw w)) (tr w))
    (line : Line (arithDivSignature F) n g)
    (hconst : ∀ a, line.op = .const a → P (cst a).1 ∧ P (cst a).2)
    (hdiv : ∀ ws : Fin 2 → Wire n g, line = ⟨.div, ws⟩ → tr (ws 1) ≠ 0) :
    ∃ (m : ℕ) (feed : Fin m → Wire n g') (blk : Circuit (arithSignature R) m 2),
      blk.size ≤ 4 ∧ allConsts P blk.program ∧
      NumDenSpec
        ((algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))).comp
          (MvPolynomial.map ι)) (g + 1)
        (blk.eval (arithInterpretationWith R C)
          (fun i => q.trace (arithInterpretationWith R C) X (feed i)) 0)
        (blk.eval (arithInterpretationWith R C)
          (fun i => q.trace (arithInterpretationWith R C) X (feed i)) 1)
        (arithDivRatInterpretation F n line.op fun s => tr (line.wires s)) := by
  let φ := (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))).comp
    (MvPolynomial.map ι)
  let trq := q.trace (arithInterpretationWith R C) X
  rcases line with ⟨op, ws⟩
  cases op with
  | add =>
    obtain ⟨hd0, hq0, hdn0, hdd0⟩ := hspec (ws 0)
    obtain ⟨hd1, hq1, hdn1, hdd1⟩ := hspec (ws 1)
    let feed : Fin 4 → Wire n g' := ![nw (ws 0), dw (ws 0), nw (ws 1), dw (ws 1)]
    refine ⟨4, feed, addPairBlock R, le_rfl, allConsts_addPairBlock P, ?_⟩
    obtain ⟨he0, he1⟩ := eval_addPairBlock (C : R → _) (fun i => trq (feed i))
    rw [he0, he1]
    refine ⟨by simpa only [feed, Matrix.cons_val, map_mul] using mul_ne_zero hd0 hd1, ?_,
      (totalDegree_add _ _).trans (max_le
        (totalDegree_mul_le_two_pow_succ hdn0 hdd1) (totalDegree_mul_le_two_pow_succ hdn1 hdd0)),
      totalDegree_mul_le_two_pow_succ hdd0 hdd1⟩
    simp only [feed, Matrix.cons_val, map_add, map_mul, arithDivRatInterpretation,
      arithDivInterpretationWith_add, ← hq0, ← hq1, div_add_div _ _ hd0 hd1]
    ring
  | mul =>
    obtain ⟨hd0, hq0, hdn0, hdd0⟩ := hspec (ws 0)
    obtain ⟨hd1, hq1, hdn1, hdd1⟩ := hspec (ws 1)
    let feed : Fin 4 → Wire n g' := ![nw (ws 0), dw (ws 0), nw (ws 1), dw (ws 1)]
    refine ⟨4, feed, mulPairBlock R 0 2 1 3, show 2 ≤ 4 by decide,
      allConsts_mulPairBlock P 0 2 1 3,
      numDenSpec_mulPair 0 2 1 3 hd0 hd1
        (fun | 0 => hdn0 | 1 => hdd0 | 2 => hdn1 | 3 => hdd1) ?_⟩
    simp only [feed, Matrix.cons_val, arithDivRatInterpretation, arithDivInterpretationWith_mul,
      ← hq0, ← hq1, div_mul_div_comm]
  | div =>
    obtain ⟨hd0, hq0, hdn0, hdd0⟩ := hspec (ws 0)
    obtain ⟨hd1, hq1, hdn1, hdd1⟩ := hspec (ws 1)
    have hn1 : φ (trq (nw (ws 1))) ≠ 0 := fun h0 =>
      hdiv ws rfl (by rw [← hq1]; change φ _ / _ = 0; rw [h0, zero_div])
    let feed : Fin 4 → Wire n g' := ![nw (ws 0), dw (ws 0), nw (ws 1), dw (ws 1)]
    refine ⟨4, feed, mulPairBlock R 0 3 1 2, show 2 ≤ 4 by decide,
      allConsts_mulPairBlock P 0 3 1 2,
      numDenSpec_mulPair 0 3 1 2 hd0 hn1
        (fun | 0 => hdn0 | 1 => hdd0 | 2 => hdn1 | 3 => hdd1) ?_⟩
    simp only [feed, Matrix.cons_val, arithDivRatInterpretation, arithDivInterpretationWith_div,
      ← hq0, ← hq1, div_div_div_eq]
  | const a =>
    obtain ⟨hPa, hPb⟩ := hconst a rfl
    obtain ⟨hden, hrat⟩ := hcst a
    refine ⟨0, Fin.elim0, constPairBlock (cst a).1 (cst a).2, show 2 ≤ 4 by decide,
      allConsts_constPairBlock hPa hPb, ?_⟩
    obtain ⟨he0, he1⟩ := eval_constPairBlock (C : R → _) (cst a).1 (cst a).2 _
    rw [he0, he1]
    let ψ : F →+* FractionRing (MvPolynomial (Fin n) F) :=
      (algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))).comp C
    have hφC (r : R) : φ (C r) = ψ (ι r) := by simp [φ, ψ]
    refine ⟨by change φ (C _) ≠ 0; rw [hφC]; exact (map_ne_zero ψ).mpr hden, ?_, by simp, by simp⟩
    change φ (C (cst a).1) / φ (C (cst a).2) = ψ a
    rw [hφC, hφC, ← map_div₀ ψ, hrat]

/-- Generic numerator–denominator simulation of a division-valid program over `F` using a
coefficient ring `R` and constant-pair representation `cst : F → R × R`. -/
private theorem exists_numDen_program {R F : Type*} [CommRing R] [Field F] {n : ℕ}
    (ι : R →+* F) (cst : F → R × R)
    (hcst : ∀ a, ι (cst a).2 ≠ 0 ∧ ι (cst a).1 / ι (cst a).2 = a)
    {P : R → Prop} (hP1 : P 1) :
    ∀ {g : ℕ} (p : Program (arithDivSignature F) n g),
      p.IsDivisionValid →
      (∀ (k : Fin g) (a : F), (p.lines k).op = .const a → P (cst a).1 ∧ P (cst a).2) →
      ∃ (g' : ℕ) (q : Program (arithSignature R) n g') (nw dw : Wire n g → Wire n g'),
        g' ≤ 4 * g + 1 ∧ allConsts P q ∧
        ∀ w, NumDenSpec
          ((algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))).comp
            (MvPolynomial.map ι)) g
          (q.trace (arithInterpretationWith R C) X (nw w))
          (q.trace (arithInterpretationWith R C) X (dw w))
          (p.trace (arithDivRatInterpretation F n) (ratVar F n) w)
  | _, .empty, _, _ => by
    let q : Program (arithSignature R) n 1 := Program.empty.gate ⟨.const 1, Fin.elim0⟩
    have hq1 : q.trace (arithInterpretationWith R C) (X : Fin n → MvPolynomial (Fin n) R)
        (.gate 0) = 1 := by
      rw [show (0 : Fin 1) = Fin.last 0 from rfl]
      dsimp only [q]
      rw [Program.trace_gate_last]; simp
    refine ⟨1, q, fun w => match w with | .input i => .input i | .gate k => k.elim0,
      fun _ => .gate 0, by omega,
      allConsts_gate (fun k => k.elim0) (fun r hr => by cases hr; exact hP1), fun w => ?_⟩
    cases w with
    | gate k => exact k.elim0
    | input i =>
      refine ⟨by rw [hq1, map_one]; exact one_ne_zero, ?_, ?_, by rw [hq1]; simp⟩
      · simp [hq1, ratVar]
      · rw [Program.trace_input, pow_zero, X]
        exact (totalDegree_monomial_le _ 1).trans (by simp)
  | _, @Program.gate _ _ g p line, hvalid, hconst => by
    obtain ⟨hvp, hvl⟩ := (Program.isDivisionValid_gate_iff p line).mp hvalid
    have hcp : ∀ (k : Fin g) (a : F), (p.lines k).op = .const a → P (cst a).1 ∧ P (cst a).2 :=
      fun k a hk => hconst k.castSucc a (by rw [Program.lines_gate_castSucc, Line.mapWires_op, hk])
    have hcl : ∀ a, line.op = .const a → P (cst a).1 ∧ P (cst a).2 :=
      fun a ha => hconst (Fin.last g) a (by rw [Program.lines_gate_last, Line.mapWires_op, ha])
    obtain ⟨g', q, nw, dw, hg', hPq, hspec⟩ := exists_numDen_program ι cst hcst hP1 p hvp hcp
    obtain ⟨m, feed, blk, hblk, hPblk, hstep⟩ :=
      exists_numDen_step ι cst hcst nw dw _ hspec line hcl hvl
    let extW (f : Wire n g → Wire n g') (out : Fin 2) : Wire n (g + 1) → Wire n (g' + blk.size)
      | .input i => (f (.input i)).castAdd blk.size
      | .gate j => if h : j.val < g then (f (.gate ⟨j.val, h⟩)).castAdd blk.size
          else Program.appendedWire feed (blk.outputs out)
    refine ⟨g' + blk.size, q.append feed blk.program, extW nw 0, extW dw 1, by omega,
      allConsts_append hPq feed hPblk, fun w => ?_⟩
    cases w with
    | input i =>
      simpa only [extW, Program.trace_append_castAdd, Program.trace_input] using
        (hspec (.input i)).mono
    | gate j =>
      by_cases hj : j.val < g
      · have hw : (Wire.gate j : Wire n (g + 1)) = (Wire.gate ⟨j.val, hj⟩ : Wire n g).castSucc :=
          congrArg Wire.gate (Fin.ext rfl)
        simp only [extW, hj, ↓reduceDIte, Program.trace_append_castAdd]
        rw [hw, Program.trace_gate_castSucc]
        exact (hspec (.gate ⟨j.val, hj⟩)).mono
      · have hlast : j = Fin.last g := Fin.ext (by have := j.isLt; simp; omega)
        subst hlast
        simp only [extW, Fin.val_last, lt_self_iff_false, ↓reduceDIte,
          Program.trace_append_appendedWire, Program.trace_gate_last]
        exact hstep

/-- **Single-division (numerator–denominator) simulation** over any field `F`: every division-valid
single-output circuit `c` of `s` gates admits a division-free two-output circuit `nd` of size at
most `4 * s + 1` whose second output is formally nonzero, whose ratio equals `c.rationalFunction 0`,
and whose two outputs both have total degree at most `2 ^ s`. -/
theorem Circuit.exists_numDen {F : Type u} [Field F] {n : ℕ}
    (c : Circuit (arithDivSignature F) n 1) (hv : c.IsDivisionValid) :
    ∃ nd : Circuit (arithSignature F) n 2,
      nd.size ≤ 4 * c.size + 1 ∧
      nd.polynomial 1 ≠ 0 ∧
      algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
          (nd.polynomial 0) /
        algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
          (nd.polynomial 1) = c.rationalFunction 0 ∧
      (nd.polynomial 0).totalDegree ≤ 2 ^ c.size ∧
      (nd.polynomial 1).totalDegree ≤ 2 ^ c.size := by
  obtain ⟨g', q, nw, dw, hg', -, hspec⟩ :=
    exists_numDen_program (RingHom.id F) (fun a => (a, 1))
      (fun a => ⟨one_ne_zero, div_one a⟩) (P := fun _ => True) trivial c.program hv
      (fun _ _ _ => ⟨trivial, trivial⟩)
  obtain ⟨hd, hrat, hdn, hdd⟩ := hspec (c.outputs 0)
  have hmap : MvPolynomial.map (RingHom.id F) = RingHom.id (MvPolynomial (Fin n) F) :=
    RingHom.ext MvPolynomial.map_id
  simp only [hmap, RingHom.comp_id] at hd hrat
  refine ⟨⟨q, ![nw (c.outputs 0), dw (c.outputs 0)]⟩, hg', ?_, hrat, hdn, hdd⟩
  intro h0
  change q.trace (arithInterpretationWith F C) X (dw (c.outputs 0)) = 0 at h0
  exact hd (by rw [h0, map_zero])

private theorem length_encRat_le_of_divCircuit_const {n : ℕ}
    (c : Circuit (arithDivSignature ℚ) n 1) (k : Fin c.size) {q : ℚ}
    (hq : (c.program.lines k).op = .const q) :
    (encRat q).length ≤ (encRatDivArithCircuit 1 ⟨n, c⟩).length := by
  set g := (c.program.lines k).code
  have hmem : g ∈ c.code.1 := by
    change (c.program.lines k).code ∈ c.program.code
    rw [Program.code_eq_ofFn_lines]
    exact List.mem_ofFn.mpr ⟨k, rfl⟩
  have h1 : (encRat q).length ≤ (ArithDivOp.encoding encRat g.1).length := by
    have hg1 : g.1 = .const q := by simpa [g, Line.code] using hq
    rw [hg1]
    change (encRat q).length ≤
      (encSum encUnit (ArithOp.encoding encRat) (.inr (.const q))).length
    rw [encSum_inr, List.length_cons]
    change (encRat q).length ≤ (encSum encBool encRat (.inr q)).length + 1
    simp [encSum_inr]
  have h2 := length_le_encProd_left (ArithDivOp.encoding encRat) (encList encNat) g
  have h3 := SizedListEncoding.length_elem_le
    (encA := Circuit.encGate (ArithDivOp.encoding encRat))
    (encL := encList (Circuit.encGate (ArithDivOp.encoding encRat))) c.code.1 g hmem
  have h4 := length_le_encProd_left (encList (Circuit.encGate (ArithDivOp.encoding encRat)))
    (encList encNat) c.code
  have h5 := length_le_encProd_right encUnary (Circuit.encCode (ArithDivOp.encoding encRat))
    (n, c.code)
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

private theorem length_encIntArithCode_of_allConsts {n L : ℕ}
    (d : Circuit (arithSignature ℤ) n 1) (hn : n ≤ L) (hs : d.size ≤ 4 * L + 1)
    (hP : allConsts (fun z : ℤ => (encIntBin z).length ≤ L + 2) d.program) :
    (encIntArithCode d.code).length ≤ 512 * (L + 1) ^ 2 := by
  have hop : ∀ g ∈ d.code.1, (ArithOp.encoding encIntBin g.1).length ≤ L + 3 := by
    intro g hg
    change g ∈ d.program.code at hg
    rw [Program.code_eq_ofFn_lines] at hg
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hg
    change (ArithOp.encoding encIntBin (d.program.lines k).op).length ≤ L + 3
    cases hk : (d.program.lines k).op with
    | add =>
      change (encSum encBool encIntBin (.inl false)).length ≤ L + 3
      simp
    | mul =>
      change (encSum encBool encIntBin (.inl true)).length ≤ L + 3
      simp
    | const z =>
      have hz := hP k z hk
      change (encSum encBool encIntBin (.inr z)).length ≤ L + 3
      enc_len
  have hwire : ∀ w : Wire n d.size, (encNat w.toNat).length ≤ 5 * L + 1 := fun w =>
    (length_encNat_le_self _).trans (w.toNat_lt.le.trans (by omega))
  have hraw := Arithmetic.length_encCode_le encIntBin d hop hwire
  nlinarith

/-- **Bit-size-preserving integer numerator–denominator simulation of rational circuits with
division.** Every division-valid `c : Circuit (arithDivSignature ℚ) n 1` of encoded length
`L = (encRatDivArithCircuit 1 ⟨n, c⟩).length` admits division-free integer circuits `N, D` of size
at most `4 * c.size + 1`, degree at most `2 ^ c.size`, and raw encoded length at most
`512 * (L + 1) ^ 2`, such that `D.polynomial 0 ≠ 0` and `N / D = c.rationalFunction 0` in
`FractionRing (MvPolynomial (Fin n) ℚ)`. -/
theorem Circuit.exists_intNumDen_of_ratDiv {n : ℕ}
    (c : Circuit (arithDivSignature ℚ) n 1) (hv : c.IsDivisionValid) :
    let L := (encRatDivArithCircuit 1 ⟨n, c⟩).length
    let φ := (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))).comp
      (MvPolynomial.map (Int.castRingHom ℚ))
    ∃ N D : Circuit (arithSignature ℤ) n 1,
      N.size ≤ 4 * c.size + 1 ∧ D.size ≤ 4 * c.size + 1 ∧
      (encIntArithCode N.code).length ≤ 512 * (L + 1) ^ 2 ∧
      (encIntArithCode D.code).length ≤ 512 * (L + 1) ^ 2 ∧
      D.polynomial 0 ≠ 0 ∧
      φ (N.polynomial 0) / φ (D.polynomial 0) = c.rationalFunction 0 ∧
      (N.polynomial 0).totalDegree ≤ 2 ^ c.size ∧
      (D.polynomial 0).totalDegree ≤ 2 ^ c.size := by
  intro L φ
  have hP1 : (encIntBin 1).length ≤ L + 2 := by
    rw [length_encIntBin]; simp
  have hconst : ∀ (k : Fin c.size) (q : ℚ), (c.program.lines k).op = .const q →
      (encIntBin q.num).length ≤ L + 2 ∧ (encIntBin (q.den : ℤ)).length ≤ L + 2 := by
    intro k q hq
    have hqL : (encRat q).length ≤ L := length_encRat_le_of_divCircuit_const c k hq
    have hnum := (length_encRat_num_le q).trans hqL
    have hden := (length_encRat_den_le q).trans hqL
    rw [encNat_apply, Nat.size_eq_bits_len] at hden
    refine ⟨by omega, ?_⟩
    rw [length_encIntBin, Int.natAbs_natCast]; omega
  obtain ⟨g', q, nw, dw, hg', hPq, hspec⟩ :=
    exists_numDen_program (Int.castRingHom ℚ) (fun r : ℚ => (r.num, (r.den : ℤ)))
      (fun r => ⟨by simp, by simpa using Rat.num_div_den r⟩)
      (P := fun z : ℤ => (encIntBin z).length ≤ L + 2) hP1 c.program hv hconst
  obtain ⟨hd, hrat, hdn, hdd⟩ := hspec (c.outputs 0)
  have hnL : n ≤ L :=
    Circuit.le_length_encCircuit (σ := arithDivSignature ℚ) (ArithDivOp.encoding encRat)
      (⟨n, c⟩ : Σ m, Circuit (arithDivSignature ℚ) m 1)
  have hsL : c.size ≤ L :=
    Circuit.size_le_length_encCircuit (σ := arithDivSignature ℚ) (ArithDivOp.encoding encRat)
      (⟨n, c⟩ : Σ m, Circuit (arithDivSignature ℚ) m 1)
  let N : Circuit (arithSignature ℤ) n 1 := ⟨q, fun _ => nw (c.outputs 0)⟩
  let D : Circuit (arithSignature ℤ) n 1 := ⟨q, fun _ => dw (c.outputs 0)⟩
  refine ⟨N, D, hg', hg',
    length_encIntArithCode_of_allConsts N hnL (by dsimp only [N]; omega) hPq,
    length_encIntArithCode_of_allConsts D hnL (by dsimp only [D]; omega) hPq,
    fun h0 => hd (by change φ (D.polynomial 0) = 0; rw [h0, map_zero]),
    hrat, hdn, hdd⟩

private theorem eval_signArith_ofArith_eq {z : ℤ} {c : Circuit (arithSignature SignType) 0 1}
    (hc : (c.mapOp (ArithOp.map ((↑) : SignType → ℤ))).polynomial 0 = C z)
    (n : ℕ) (x : Fin 0 → FractionRing (MvPolynomial (Fin n) ℚ)) :
    ((c.mapOp ArithDivOp.ofArith).mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).eval
        (arithDivRatInterpretation ℚ n) x 0 =
      algebraMap (MvPolynomial (Fin n) ℚ)
        (FractionRing (MvPolynomial (Fin n) ℚ)) (C (z : ℚ)) := by
  let φn : ℚ →+* FractionRing (MvPolynomial (Fin n) ℚ) :=
    (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))).comp C
  let hom : MvPolynomial (Fin 0) ℤ →+* FractionRing (MvPolynomial (Fin n) ℚ) :=
    (φn.comp (Int.castRingHom ℚ)).comp (MvPolynomial.eval Fin.elim0)
  have hcast : (hom ∘ C) ∘ ((↑) : SignType → ℤ) = φn ∘ ((↑) : SignType → ℚ) :=
    funext fun t => by cases t <;> simp [hom]
  let Idiv := arithDivInterpretationWith SignType (φn ∘ ((↑) : SignType → ℚ))
  let Iarith := arithInterpretationWith SignType (φn ∘ ((↑) : SignType → ℚ))
  have h0 : ((c.mapOp ArithDivOp.ofArith).mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).eval
      (arithDivRatInterpretation ℚ n) x 0 = c.eval Iarith x 0 := by
    change ((c.mapOp ArithDivOp.ofArith).mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).eval
        (arithDivInterpretationWith ℚ φn) x 0 = _
    rw [Circuit.eval_mapOp (I := Idiv), Circuit.eval_mapOp (I := Iarith)]
  have h1 : hom (C z) = (c.mapOp (ArithOp.map ((↑) : SignType → ℤ))).eval
      (arithInterpretationWith ℤ (hom ∘ C)) (hom ∘ X) 0 := by
    rw [← hc, Circuit.polynomial, Circuit.map_eval_arith hom]
  have : (ArithOp.map ((↑) : SignType → ℤ)).Preserves
      (arithInterpretationWith SignType ((hom ∘ C) ∘ ((↑) : SignType → ℤ)))
      (arithInterpretationWith ℤ (hom ∘ C)) :=
    ⟨fun op _ => by cases op <;> rfl⟩
  have h2 : (c.mapOp (ArithOp.map ((↑) : SignType → ℤ))).eval
      (arithInterpretationWith ℤ (hom ∘ C)) (hom ∘ X) 0 = c.eval Iarith x 0 := by
    rw [Circuit.eval_mapOp
        (I := arithInterpretationWith SignType ((hom ∘ C) ∘ ((↑) : SignType → ℤ))),
      hcast]
    exact congrArg (fun f => c.eval Iarith f 0) (funext fun i => i.elim0)
  rw [h0, ← h2, ← h1]
  simp [hom, φn]

private theorem map_ofArith_line_ne_div (c : Circuit (arithSignature SignType) 0 1)
    (j : Fin c.size) :
    ArithDivOp.map ((↑) : SignType → ℚ) ((c.program.mapOp ArithDivOp.ofArith).lines j).op ≠
      .div := by
  rw [Program.lines_mapOp, Line.mapOp_op]
  cases (c.program.lines j).op <;> simp [ArithDivOp.ofArith, ArithDivOp.map]

private theorem no_div_append_ofArith (cn cd : Circuit (arithSignature SignType) 0 1)
    (k : Fin ((cn.mapOp ArithDivOp.ofArith).size + (cd.mapOp ArithDivOp.ofArith).size)) :
    ((((cn.mapOp ArithDivOp.ofArith).program.append Fin.elim0
      (cd.mapOp ArithDivOp.ofArith).program).mapOp
        (ArithDivOp.map ((↑) : SignType → ℚ))).lines k).op ≠ .div := by
  rw [Program.lines_mapOp, Line.mapOp_op]
  revert k
  refine Fin.addCases (fun j => ?_) (fun j => ?_)
  · rw [Program.lines_append_castAdd, Line.mapWires_op]
    exact map_ofArith_line_ne_div cn j
  · rw [Program.lines_append_natAdd, Line.mapWires_op]
    exact map_ofArith_line_ne_div cd j

private theorem exists_signRatConst (q : ℚ) :
    ∃ d : Circuit (arithDivSignature SignType) 0 1,
      d.size ≤ 3 * (ArithDivOp.encoding encRat (.const q)).length ∧
      ∀ (n : ℕ) (x : Fin 0 → FractionRing (MvPolynomial (Fin n) ℚ)),
        (d.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).eval
            (arithDivRatInterpretation ℚ n) x 0 =
          algebraMap (MvPolynomial (Fin n) ℚ)
            (FractionRing (MvPolynomial (Fin n) ℚ)) (C q) ∧
        ∀ (j : Fin d.size) (ws : Fin 2 → Wire 0 d.size),
          (d.program.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).lines j = ⟨.div, ws⟩ →
            (d.program.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).trace
              (arithDivRatInterpretation ℚ n) x (ws 1) ≠ 0 := by
  obtain ⟨cn, hcn_poly, hcn_sz⟩ := Arithmetic.exists_signCircuit_int q.num
  obtain ⟨cd, hcd_poly, hcd_sz⟩ := Arithmetic.exists_signCircuit_int (q.den : ℤ)
  let cn' := cn.mapOp ArithDivOp.ofArith
  let cd' := cd.mapOp ArithDivOp.ofArith
  let p₁ := cn'.program.append Fin.elim0 cd'.program
  let wNum : Wire 0 (cn'.size + cd'.size) := (cn'.outputs 0).castAdd cd'.size
  let wDen : Wire 0 (cn'.size + cd'.size) := Program.appendedWire Fin.elim0 (cd'.outputs 0)
  let d : Circuit (arithDivSignature SignType) 0 1 :=
    ⟨p₁.gate ⟨.div, ![wNum, wDen]⟩, fun _ => .gate (Fin.last (cn'.size + cd'.size))⟩
  refine ⟨d, ?_, fun n x => ?_⟩
  · have hlen : (ArithDivOp.encoding encRat (.const q)).length = (encRat q).length + 2 := by
      simp [ArithDivOp.encoding, ArithDivOp.equivSum, ArithOp.encoding, ArithOp.equivSum]
    rw [hlen, length_encRat]
    change cn.size + cd.size + 1 ≤ _
    rw [Int.natAbs_natCast] at hcd_sz
    omega
  · let φ := ArithDivOp.map ((↑) : SignType → ℚ)
    let I := arithDivRatInterpretation ℚ n
    let φn : ℚ →+* FractionRing (MvPolynomial (Fin n) ℚ) :=
      (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))).comp C
    have hpmap := Program.mapOp_append (φ := φ) cn'.program Fin.elim0 cd'.program
    have hwnum : (p₁.mapOp φ).trace I x wNum = φn q.num := by
      rw [hpmap, Program.trace_append_castAdd]
      exact eval_signArith_ofArith_eq hcn_poly n x
    have hwden : (p₁.mapOp φ).trace I x wDen = φn q.den := by
      rw [hpmap, Program.trace_append_appendedWire]
      exact eval_signArith_ofArith_eq hcd_poly n _
    refine ⟨?_, fun j ws hj => ?_⟩
    · change ((p₁.mapOp φ).gate (Line.mapOp φ ⟨.div, ![wNum, wDen]⟩)).trace I x
          (.gate (Fin.last _)) = φn q
      rw [Program.trace_gate_last]
      change (p₁.mapOp φ).trace I x wNum / (p₁.mapOp φ).trace I x wDen = φn q
      rw [hwnum, hwden, ← map_div₀ φn, Rat.num_div_den]
    · refine Fin.lastCases (fun hj => ?_) (fun k hk => ?_) j hj
      · rw [Program.mapOp_gate, Program.lines_gate_last] at hj
        have hws : ws 1 = wDen.castSucc := by
          cases hj
          rfl
        rw [hws, Program.mapOp_gate, Program.trace_gate_castSucc, hwden]
        exact (map_ne_zero φn).mpr (Nat.cast_ne_zero.mpr q.den_nz)
      · rw [Program.mapOp_gate, Program.lines_gate_castSucc] at hk
        exact absurd (congrArg Line.op hk) (no_div_append_ofArith cn cd k)

private def signRatImpl (constC : ℚ → Circuit (arithDivSignature SignType) 0 1) :
    ∀ op : ArithDivOp ℚ, Circuit (arithDivSignature SignType) (ArithDivOp.arity ℚ op) 1
  | .add => ⟨Program.empty.gate ⟨.add, .input⟩, fun _ => .gate 0⟩
  | .mul => ⟨Program.empty.gate ⟨.mul, .input⟩, fun _ => .gate 0⟩
  | .div => ⟨Program.empty.gate ⟨.div, .input⟩, fun _ => .gate 0⟩
  | .const q => constC q

private theorem signRatImpl_computes
    {constC : ℚ → Circuit (arithDivSignature SignType) 0 1}
    (hconst : ∀ q (n : ℕ) (x : Fin 0 → FractionRing (MvPolynomial (Fin n) ℚ)),
      (constC q |>.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).eval
          (arithDivRatInterpretation ℚ n) x 0 =
        algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) (C q))
    (n : ℕ) (op : ArithDivOp ℚ) :
    (signRatImpl constC op).Computes
      (arithDivInterpretationWith SignType
        (((algebraMap (MvPolynomial (Fin n) ℚ)
          (FractionRing (MvPolynomial (Fin n) ℚ))).comp C) ∘ ((↑) : SignType → ℚ)))
      (single (arithDivRatInterpretation ℚ n op)) := by
  intro x
  funext j
  rw [Fin.eq_zero j]
  let φn : ℚ →+* FractionRing (MvPolynomial (Fin n) ℚ) :=
    (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))).comp C
  change (signRatImpl constC op).eval
      (arithDivInterpretationWith SignType (φn ∘ ((↑) : SignType → ℚ))) x 0 =
    arithDivRatInterpretation ℚ n op x
  rw [← Circuit.eval_mapOp (φ := ArithDivOp.map ((↑) : SignType → ℚ))
    (J := arithDivInterpretationWith ℚ φn)]
  cases op with
  | add | mul | div => rfl
  | const q => exact hconst q n x

private theorem simulate_signRatDiv_prog
    {constC : ℚ → Circuit (arithDivSignature SignType) 0 1}
    (hconst_spec : ∀ q (n : ℕ) (x : Fin 0 → FractionRing (MvPolynomial (Fin n) ℚ)),
      (constC q |>.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).eval
          (arithDivRatInterpretation ℚ n) x 0 =
        algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ)) (C q) ∧
      ∀ (j : Fin (constC q).size) (ws : Fin 2 → Wire 0 (constC q).size),
        ((constC q).program.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).lines j = ⟨.div, ws⟩ →
          ((constC q).program.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).trace
            (arithDivRatInterpretation ℚ n) x (ws 1) ≠ 0)
    {n : ℕ} :
    ∀ {g : ℕ} (p : Program (arithDivSignature ℚ) n g), p.IsDivisionValid →
      ((p.simulateProgram (signRatImpl constC)).mapOp
        (ArithDivOp.map ((↑) : SignType → ℚ))).IsDivisionValid
  | _, .empty, _ => fun k => k.elim0
  | _, .gate q ⟨op, lws⟩, hp => by
    obtain ⟨hqv, hlv⟩ := (Program.isDivisionValid_gate_iff q ⟨op, lws⟩).mp hp
    change (((q.simulateProgram _).append _ _).mapOp _).IsDivisionValid
    rw [Program.mapOp_append, Program.isDivisionValid_append]
    refine ⟨simulate_signRatDiv_prog hconst_spec q hqv, ?_⟩
    cases op with
    | add | mul =>
      intro j ws hj
      dsimp only [signRatImpl] at j hj
      have hop := congrArg Line.op hj
      rw [Program.lines_mapOp, Line.mapOp_op, show j = Fin.last 0 from Fin.ext (by omega),
        Program.lines_gate_last] at hop
      cases hop
    | const a => exact (hconst_spec a n _).2
    | div =>
      intro j ws hj
      dsimp only [signRatImpl, arithDivSignature, ArithDivOp.arity] at j ws hj ⊢
      have hws : ws 1 = .input 1 := by
        have hj0 : j = Fin.last 0 := Fin.ext (by omega)
        subst hj0
        rw [Program.lines_mapOp, Program.lines_gate_last] at hj
        cases hj
        rfl
      rw [hws, Program.trace_input]
      let φn : ℚ →+* FractionRing (MvPolynomial (Fin n) ℚ) :=
        (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))).comp C
      have htr := Program.trace_simulate q (signRatImpl constC)
        (signRatImpl_computes (fun a m x => (hconst_spec a m x).1) n) (ratVar ℚ n)
      have hmap : (((q.simulateProgram (signRatImpl constC)).mapOp
          (ArithDivOp.map ((↑) : SignType → ℚ))).trace
            (arithDivRatInterpretation ℚ n) (ratVar ℚ n)
            (q.simulateRenaming (signRatImpl constC) (lws 1))) =
          (q.simulateProgram (signRatImpl constC)).trace
            (arithDivInterpretationWith SignType (φn ∘ ((↑) : SignType → ℚ)))
            (ratVar ℚ n) (q.simulateRenaming (signRatImpl constC) (lws 1)) := by
        cases q.simulateRenaming (signRatImpl constC) (lws 1) with
        | input => rfl
        | gate k =>
          change ((q.simulateProgram (signRatImpl constC)).mapOp _).eval
              (arithDivInterpretationWith ℚ φn) (ratVar ℚ n) k = _
          exact congrFun ((q.simulateProgram (signRatImpl constC)).eval_mapOp
            (φ := ArithDivOp.map ((↑) : SignType → ℚ))
            (I := arithDivInterpretationWith SignType (φn ∘ ((↑) : SignType → ℚ)))
            (J := arithDivInterpretationWith ℚ φn) (ratVar ℚ n)) k
      dsimp only [φn] at hmap
      change (((q.simulateProgram (signRatImpl constC)).mapOp
          (ArithDivOp.map ((↑) : SignType → ℚ))).trace
            (arithDivRatInterpretation ℚ n) (ratVar ℚ n)
            (q.simulateRenaming (signRatImpl constC) (lws 1))) ≠ 0
      have htr' : (q.simulateProgram (signRatImpl constC)).trace
          (arithDivInterpretationWith SignType
            (((algebraMap (MvPolynomial (Fin n) ℚ)
              (FractionRing (MvPolynomial (Fin n) ℚ))).comp C) ∘ ((↑) : SignType → ℚ)))
          (ratVar ℚ n) (q.simulateRenaming (signRatImpl constC) (lws 1)) =
          q.trace (arithDivRatInterpretation ℚ n) (ratVar ℚ n) (lws 1) :=
        congrFun htr (lws 1)
      rw [hmap, htr']
      exact hlv lws rfl

/-- Simulate a division-valid rational circuit `c` by a circuit over `arithDivSignature SignType`
(constants `0`, `1`, and `-1` only) whose cast circuit is division-valid, computes the same
rational function, and has size at most `3 * (encRatDivArithCircuit 1 ⟨n, c⟩).length`. -/
theorem Circuit.exists_signRatDivCircuit {n : ℕ} (c : Circuit (arithDivSignature ℚ) n 1)
    (hv : c.IsDivisionValid) :
    ∃ d : Circuit (arithDivSignature SignType) n 1,
      ((d.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).IsDivisionValid) ∧
      (d.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).rationalFunction 0 =
        c.rationalFunction 0 ∧
      d.size ≤ 3 * (encRatDivArithCircuit 1 ⟨n, c⟩).length := by
  choose constC hconst_sz hconst_spec using exists_signRatConst
  let impl := signRatImpl constC
  refine ⟨c.simulate impl, simulate_signRatDiv_prog hconst_spec c.program hv, ?_, ?_⟩
  · let φn : ℚ →+* FractionRing (MvPolynomial (Fin n) ℚ) :=
      (algebraMap (MvPolynomial (Fin n) ℚ) (FractionRing (MvPolynomial (Fin n) ℚ))).comp C
    change ((c.simulate impl).mapOp _).eval (arithDivInterpretationWith ℚ φn) (ratVar ℚ n) 0 =
      c.eval (arithDivRatInterpretation ℚ n) (ratVar ℚ n) 0
    rw [Circuit.eval_mapOp (φ := ArithDivOp.map ((↑) : SignType → ℚ))
        (I := arithDivInterpretationWith SignType (φn ∘ ((↑) : SignType → ℚ)))
        (J := arithDivInterpretationWith ℚ φn),
      Circuit.eval_simulate c impl
        (signRatImpl_computes (fun q m x => (hconst_spec q m x).1) n)]
  · have himpl (op : ArithDivOp ℚ) :
        (impl op).size ≤ 3 * (ArithDivOp.encoding encRat op).length := by
      cases op with
      | add | mul => simp [impl, signRatImpl, ArithDivOp.encoding, ArithDivOp.equivSum,
          ArithOp.encoding, ArithOp.equivSum]
      | div => simp [impl, signRatImpl, ArithDivOp.encoding, ArithDivOp.equivSum]
      | const a => exact hconst_sz a
    rw [Circuit.size_simulate, Program.cost_eq_sum]
    have hsum : ∑ k, (impl (c.program.lines k).op).size ≤
        3 * c.program.cost fun op => (ArithDivOp.encoding encRat op).length := by
      rw [Program.cost_eq_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => himpl (c.program.lines k).op
    refine hsum.trans (Nat.mul_le_mul_left 3
      ((Program.cost_length_le_length_encList _ c.program).trans ?_))
    rw [encRatDivArithCircuit, Circuit.encCircuit_apply, length_encProd, Circuit.encCode,
      length_encProd]
    change _ ≤ _ + (2 * (encList (Circuit.encGate (ArithDivOp.encoding encRat))
      c.program.code).length + 1 + _)
    omega

/-- A circuit over `arithDivSignature SignType`, read as a rational division circuit, has encoded
length quadratic in its numbers of inputs and gates. -/
theorem Circuit.length_encRatDiv_mapOp_sign_le {N : ℕ}
    (d : Circuit (arithDivSignature SignType) N 1) :
    (encRatDivArithCircuit 1
        ⟨N, d.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))⟩).length ≤
      128 * (N + d.size + 1) ^ 2 := by
  have hop : ∀ g ∈ (d.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).code.1,
      (ArithDivOp.encoding encRat g.1).length ≤ 8 := by
    intro g hg
    change g ∈ (d.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).program.code at hg
    rw [Program.code_eq_ofFn_lines] at hg
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hg
    let k' : Fin d.size := k
    change (ArithDivOp.encoding encRat
      ((d.program.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).lines k').op).length ≤ 8
    rw [Program.lines_mapOp, Line.mapOp_op]
    rcases (d.program.lines k').op with _ | _ | _ | t
    · change (ArithDivOp.encoding encRat .add).length ≤ 8
      simp [ArithDivOp.encoding, ArithDivOp.equivSum, ArithOp.encoding, ArithOp.equivSum]
    · change (ArithDivOp.encoding encRat .mul).length ≤ 8
      simp [ArithDivOp.encoding, ArithDivOp.equivSum, ArithOp.encoding, ArithOp.equivSum]
    · change (ArithDivOp.encoding encRat .div).length ≤ 8
      simp [ArithDivOp.encoding, ArithDivOp.equivSum]
    · have ht : (encRat (t : ℚ)).length ≤ 6 := by
        cases t <;> simp
      change (encSum encUnit (ArithOp.encoding encRat) (.inr (.const (t : ℚ)))).length ≤ 8
      simp only [encSum_inr, List.length_cons, ArithOp.encoding, ArithOp.equivSum,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
      omega
  have harity : ∀ k : Fin (d.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).size,
      (arithDivSignature ℚ).Arity
        ((d.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).program.lines k).op ≤ 2 := by
    intro k
    let k' : Fin d.size := k
    change (arithDivSignature ℚ).Arity
      ((d.program.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))).lines k').op ≤ 2
    rw [Program.lines_mapOp, Line.mapOp_op]
    rcases (d.program.lines k').op with _ | _ | _ | t
    · exact Nat.le_refl 2
    · exact Nat.le_refl 2
    · exact Nat.le_refl 2
    · exact Nat.zero_le 2
  have hraw := Circuit.length_encCircuit_le_of_arity_le
    (d.mapOp (ArithDivOp.map ((↑) : SignType → ℚ))) (ArithDivOp.encoding encRat) (K := 2) (P := 8)
    harity hop
  rw [Circuit.size_mapOp] at hraw
  nlinarith

end NumDen

/-! ### Sparse shifting, triangular back-substitution, and division-elimination steps -/

section Strassen

/-- Shift only the coordinates in `U` by `a i`, leaving all other coordinates as zero-gate
wirings. -/
private def shiftCircuitOn {K : Type u} {n : ℕ} (U : Finset (Fin n)) (a : Fin n → K) :
    Circuit (arithSignature K) n n :=
  Circuit.pi fun i =>
    if i ∈ U then
      (Circuit.oneGate (σ := arithSignature K) .add ![0, 1]).comp
        ((Circuit.wiring (arithSignature K) ![i]).append
          (Circuit.oneGate (σ := arithSignature K) (.const (a i)) Fin.elim0))
    else
      Circuit.wiring (arithSignature K) ![i]

private theorem size_shiftCircuitOn {K : Type u} {n : ℕ} (U : Finset (Fin n)) (a : Fin n → K) :
    (shiftCircuitOn U a).size = 2 * U.card := by
  rw [shiftCircuitOn, Circuit.size_pi]
  have hterm (i : Fin n) :
      (if i ∈ U then
        (Circuit.oneGate (σ := arithSignature K) .add ![0, 1]).comp
          ((Circuit.wiring (arithSignature K) ![i]).append
            (Circuit.oneGate (σ := arithSignature K) (.const (a i)) Fin.elim0))
      else Circuit.wiring (arithSignature K) ![i]).size = if i ∈ U then 2 else 0 := by
    split_ifs <;> simp [Circuit.size_comp, Circuit.size_append]
  simp only [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]

private theorem polynomial_comp_shiftCircuitOn {K : Type u} [CommSemiring K] {n m : ℕ}
    (c : Circuit (arithSignature K) n m) (U : Finset (Fin n)) (a : Fin n → K) (j : Fin m) :
    (c.comp (shiftCircuitOn U a)).polynomial j =
      MvPolynomial.shift (fun i => if i ∈ U then a i else 0) (c.polynomial j) := by
  rw [MvPolynomial.shift, Circuit.aeval_polynomial_mvPolynomial, Circuit.polynomial,
    Circuit.eval_comp]
  congr 1 with i : 1
  simp only [shiftCircuitOn, Circuit.eval_pi]
  split_ifs with hi
  · simp only [Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append, Circuit.eval_wiring,
      arithInterpretationWith_add, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl,
      show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl, Fin.append_left, Fin.append_right]
    simp
  · simp [Circuit.eval_wiring]

/-- Triangular back-substitution recurrence computing the degree-`e` quotient component from the
input vector `v : Fin (2 * (d + 1)) → A` (where `v (0, e) = f_e`, `v (1, e) = g_e`) and `u = g_0⁻¹`.
For `e > d` it returns `0`. -/
private noncomputable def backSubVal {A : Type*} [CommRing A] (d : ℕ) (u : A)
    (v : Fin (2 * (d + 1)) → A) : ℕ → A
  | e =>
    if he : e ≤ d then
      u * (v (finProdFinEquiv (0, ⟨e, Nat.lt_succ_of_le he⟩)) +
        (-1) * ∑ j : Fin e,
          v (finProdFinEquiv (1, ⟨e - j.val, by omega⟩)) * backSubVal d u v j.val)
    else 0
termination_by e => e

private theorem backSubVal_eq {A : Type*} [CommRing A] {d e : ℕ} (he : e ≤ d) (u : A)
    (v : Fin (2 * (d + 1)) → A) :
    backSubVal d u v e =
      u * (v (finProdFinEquiv (0, ⟨e, Nat.lt_succ_of_le he⟩)) +
        (-1) * ∑ j : Fin e,
          v (finProdFinEquiv (1, ⟨e - j.val, by omega⟩)) * backSubVal d u v j.val) := by
  rw [backSubVal, dite_eq_left he]

/-- When `N = P * D` and `D.coeff 0 ≠ 0`, `backSubVal` evaluated with `C (D.coeff 0)⁻¹` recovers
`homogeneousComponent e P` for every `e ≤ d`. -/
private theorem backSubVal_eq_homogeneousComponent {F : Type u} [Field F] {n d : ℕ}
    {N D P : MvPolynomial (Fin n) F} (hN : N = P * D) (hD0 : D.coeff 0 ≠ 0)
    (v : Fin (2 * (d + 1)) → MvPolynomial (Fin n) F)
    (hv0 : ∀ e : Fin (d + 1), v (finProdFinEquiv (0, e)) = homogeneousComponent e N)
    (hv1 : ∀ e : Fin (d + 1), v (finProdFinEquiv (1, e)) = homogeneousComponent e D) :
    ∀ e ≤ d, backSubVal d (C (D.coeff 0)⁻¹) v e = homogeneousComponent e P := by
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro he
    rw [backSubVal_eq he, hv0 ⟨e, Nat.lt_succ_of_le he⟩]
    have hsum : (∑ j : Fin e, v (finProdFinEquiv (1, ⟨e - j.val, by omega⟩)) *
          backSubVal d (C (D.coeff 0)⁻¹) v j.val) =
        ∑ j ∈ Finset.range e, homogeneousComponent j P * homogeneousComponent (e - j) D := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hv1 ⟨e - j.val, by omega⟩, ih j.val j.isLt (by omega), mul_comm]
    have hmul : homogeneousComponent e N =
        (∑ j ∈ Finset.range e, homogeneousComponent j P * homogeneousComponent (e - j) D) +
          homogeneousComponent e P * C (D.coeff 0) := by
      rw [hN, homogeneousComponent_mul_eq_sum,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => homogeneousComponent a P * homogeneousComponent b D),
        Finset.sum_range_succ, Nat.sub_self, homogeneousComponent_zero]
    rw [hsum, hmul]
    have hinv : (C (D.coeff 0)⁻¹ : MvPolynomial (Fin n) F) * C (D.coeff 0) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hD0, map_one]
    calc C (D.coeff 0)⁻¹ *
          ((∑ j ∈ Finset.range e, homogeneousComponent j P * homogeneousComponent (e - j) D) +
            homogeneousComponent e P * C (D.coeff 0) +
            (-1) * ∑ j ∈ Finset.range e,
              homogeneousComponent j P * homogeneousComponent (e - j) D)
        = (C (D.coeff 0)⁻¹ * C (D.coeff 0)) * homogeneousComponent e P := by ring
      _ = homogeneousComponent e P := by rw [hinv, one_mul]

/-- Synthesize the first `k` triangular back-substitution values `backSubVal d (C u) · 0, …, k - 1`
from a base set containing the inputs and the constants `0`, `-1`, and `C u`, using at most
`k * (k + 2)` gates. -/
private theorem synthesis_backSub_prefix {F : Type u} [Field F] {n : ℕ} (d : ℕ) (u : F)
    {base : Set ((Fin (2 * (d + 1)) → MvPolynomial (Fin n) F) → MvPolynomial (Fin n) F)}
    (hin : inputs (2 * (d + 1)) ⊆ base)
    (h0 : (fun _ => (0 : MvPolynomial (Fin n) F)) ∈ base)
    (hm1 : (fun _ => (-1 : MvPolynomial (Fin n) F)) ∈ base)
    (hu : (fun _ => (C u : MvPolynomial (Fin n) F)) ∈ base) :
    ∀ k ≤ d + 1,
      Synthesis (arithInterpretationWith F (C : F → MvPolynomial (Fin n) F)) base
        (Set.range fun j : Fin k => fun v => backSubVal d (C u) v j.val) (k * (k + 2)) := by
  let A := MvPolynomial (Fin n) F
  let I := arithInterpretationWith F (C : F → A)
  let qFn (e : ℕ) : (Fin (2 * (d + 1)) → A) → A := fun v => backSubVal d (C u) v e
  let qSet (k : ℕ) : Set ((Fin (2 * (d + 1)) → A) → A) := Set.range fun j : Fin k => qFn j.val
  intro k
  induction k with
  | zero =>
    intro _
    exact Synthesis.of_subset (by rintro _ ⟨j, -⟩; exact j.elim0)
  | succ k ih =>
    intro hk
    have hkd : k ≤ d := Nat.lt_succ_iff.mp hk
    let S := base ∪ qSet k
    have hsum : Synthesis I S
        {fun v => ∑ j : Fin k, v (finProdFinEquiv (1, ⟨k - j.val, by omega⟩)) * qFn j.val v}
        (2 * k) := by
      have hs := Synthesis.arith_sum (K := F) (constant := (C : F → A)) (s := S)
        (Finset.univ : Finset (Fin k))
        (fun j v => v (finProdFinEquiv (1, ⟨k - j.val, by omega⟩)) * qFn j.val v)
        (fun _ => 1) (Set.mem_union_left _ h0) fun j _ =>
          Synthesis.arith_mul (Set.mem_union_left _ (hin ⟨_, rfl⟩))
            (Set.mem_union_right _ ⟨j, rfl⟩)
      simpa [mul_comm] using hs
    have hneg := hsum.trans (Synthesis.arith_mul
      (Set.mem_union_left _ (Set.mem_union_left _ hm1)) (Set.mem_union_right _ rfl))
    have hdiff := hneg.trans (Synthesis.arith_add
      (Set.mem_union_left _ (Set.mem_union_left _ (hin ⟨finProdFinEquiv (0, ⟨k, hk⟩), rfl⟩)))
      (Set.mem_union_right _ rfl))
    have hqk : Synthesis I S {qFn k} (2 * k + 1 + 1 + 1) := by
      have hstep := hdiff.trans (Synthesis.arith_mul
        (Set.mem_union_left _ (Set.mem_union_left _ hu)) (Set.mem_union_right _ rfl))
      have heq : (fun v => C u * (v (finProdFinEquiv (0, ⟨k, hk⟩)) +
          (-1) * ∑ j : Fin k, v (finProdFinEquiv (1, ⟨k - j.val, by omega⟩)) * qFn j.val v)) =
          qFn k := funext fun v => (backSubVal_eq hkd (C u) v).symm
      rwa [heq] at hstep
    refine ((ih (by omega)).comp hqk).mono Set.Subset.rfl ?_ (by nlinarith)
    rintro _ ⟨j, rfl⟩
    exact Fin.lastCases (Set.mem_union_right _ rfl) (fun i => Set.mem_union_left _ ⟨i, rfl⟩) j

/-- Synthesize `∑ e : Fin (d + 1), backSubVal d (C u) v e` from the `2 * (d + 1)` homogeneous
component inputs in at most `7 * (d + 1) ^ 2` gates. -/
private theorem exists_backSubCircuit {F : Type u} [Field F] {n : ℕ} (d : ℕ) (u : F) :
    ∃ bs : Circuit (arithSignature F) (2 * (d + 1)) 1,
      bs.size ≤ 7 * (d + 1) ^ 2 ∧
      ∀ v : Fin (2 * (d + 1)) → MvPolynomial (Fin n) F,
        bs.eval (arithInterpretationWith F C) v 0 =
          ∑ e : Fin (d + 1), backSubVal d (C u) v e.val := by
  let A := MvPolynomial (Fin n) F
  let I := arithInterpretationWith F (C : F → A)
  let base : Set ((Fin (2 * (d + 1)) → A) → A) :=
    inputs (2 * (d + 1)) ∪ ({fun _ => (0 : A)} ∪ ({fun _ => (-1 : A)} ∪ {fun _ => C u}))
  have hconsts : Synthesis I (inputs (2 * (d + 1)))
      ({fun _ => (0 : A)} ∪ ({fun _ => (-1 : A)} ∪ {fun _ => C u})) 3 := by
    have h0 : Synthesis I (inputs (2 * (d + 1))) {fun _ => (0 : A)} 1 := by
      simpa [I] using Synthesis.arith_const (K := F) (constant := (C : F → A))
        (s := inputs (2 * (d + 1))) 0
    have hm1 : Synthesis I (inputs (2 * (d + 1))) {fun _ => (-1 : A)} 1 := by
      simpa [I] using Synthesis.arith_const (K := F) (constant := (C : F → A))
        (s := inputs (2 * (d + 1))) (-1)
    exact h0.union (hm1.union (Synthesis.arith_const u))
  let qFn (e : ℕ) : (Fin (2 * (d + 1)) → A) → A := fun v => backSubVal d (C u) v e
  let qSet : Set ((Fin (2 * (d + 1)) → A) → A) := Set.range fun j : Fin (d + 1) => qFn j.val
  have h0_base : (fun _ : Fin (2 * (d + 1)) → A => (0 : A)) ∈ base := by simp [base]
  have hrec : Synthesis I base qSet ((d + 1) * (d + 1 + 2)) :=
    synthesis_backSub_prefix d u Set.subset_union_left h0_base
      (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
      (d + 1) le_rfl
  have htot : Synthesis I (base ∪ qSet) {fun v => ∑ e : Fin (d + 1), qFn e.val v} (d + 1) := by
    have hs := Synthesis.arith_sum (K := F) (constant := (C : F → A)) (s := base ∪ qSet)
      (Finset.univ : Finset (Fin (d + 1))) (fun e => qFn e.val) (fun _ => 0)
      (Set.mem_union_left _ h0_base) fun e _ =>
        Synthesis.of_mem (Set.mem_union_right _ ⟨e, rfl⟩)
    simpa using hs
  have hall : Synthesis I (inputs (2 * (d + 1)))
      {fun v => ∑ e : Fin (d + 1), qFn e.val v} (7 * (d + 1) ^ 2) :=
    (hconsts.trans (hrec.trans htot)).mono Set.Subset.rfl Set.Subset.rfl (by nlinarith)
  obtain ⟨bs, hbs, hsz⟩ := hall.exists_circuit
  exact ⟨bs, hsz, fun v => congrFun (hbs v) 0⟩

/-- Intermediate helper, after [Strassen1973b], and not the cited division-elimination theorem
itself: single-output (`m = 1`), total-gate elimination from a single `(N, D)` pair and a non-root
`a` of `D`. If `nd` computes `(N, D)` with `N = P * D`, `P.totalDegree ≤ d`, and `eval a D ≠ 0`
over any field `F`, then `P` is computed by a division-free circuit of total gate count at most
`(19 * nd.size + 24) * (d + 1) ^ 2` (counting constants, additions, and multiplications rather than
nonscalar cost; independent of `n` and valid in every characteristic, including `d = 0` and
`n = 0`). -/
theorem Circuit.exists_divFree_of_numDen_eval_ne_zero {F : Type u} [Field F] {n d : ℕ}
    (nd : Circuit (arithSignature F) n 2) {P : MvPolynomial (Fin n) F}
    (hN : nd.polynomial 0 = P * nd.polynomial 1) (hd : P.totalDegree ≤ d)
    {a : Fin n → F} (ha : MvPolynomial.eval a (nd.polynomial 1) ≠ 0) :
    ∃ c' : Circuit (arithSignature F) n 1,
      c'.size ≤ (19 * nd.size + 24) * (d + 1) ^ 2 ∧ c'.polynomial 0 = P := by
  let U := nd.inputSupport
  let a' : Fin n → F := fun i => if i ∈ U then a i else 0
  have ha' : MvPolynomial.eval a' (nd.polynomial 1) ≠ 0 := by
    have hdep := congrFun (nd.dependsOn_eval (arithInterpretation F)
      (x := a') (y := a) fun i hi => ite_eq_left (Finset.mem_coe.mp hi)) 1
    rwa [Circuit.eval_polynomial, hdep, ← Circuit.eval_polynomial]
  let ndS := nd.comp (shiftCircuitOn U a)
  have hndS0 : ndS.polynomial 0 = MvPolynomial.shift a' (nd.polynomial 0) :=
    polynomial_comp_shiftCircuitOn nd U a 0
  have hndS1 : ndS.polynomial 1 = MvPolynomial.shift a' (nd.polynomial 1) :=
    polynomial_comp_shiftCircuitOn nd U a 1
  obtain ⟨hom, hhom_sz, hhom⟩ := ndS.exists_homogeneousComponents d
  set D' := MvPolynomial.shift a' (nd.polynomial 1)
  set P' := MvPolynomial.shift a' P
  have hD'0 : D'.coeff 0 ≠ 0 := by rwa [MvPolynomial.coeff_zero_shift]
  obtain ⟨bs, hbs_sz, hbs⟩ := exists_backSubCircuit (n := n) d (D'.coeff 0)⁻¹
  let c' := (bs.comp hom).comp (shiftCircuitOn U fun i => -a i)
  have hU : U.card ≤ 2 + nd.size := by
    simpa using nd.card_inputSupport_le_size nd.fanInAtMost_two_arith
  refine ⟨c', ?_, ?_⟩
  · have hndS_sz : ndS.size = 2 * U.card + nd.size := by
      simp [ndS, Circuit.size_comp, size_shiftCircuitOn]
    have hc'_sz : c'.size = 2 * U.card + (hom.size + bs.size) := by
      simp [c', Circuit.size_comp, size_shiftCircuitOn]
    have hd1 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos d)
    nlinarith
  · have hbs_hom : (bs.comp hom).polynomial 0 = P' := by
      rw [Circuit.polynomial, Circuit.eval_comp, hbs]
      have hNS : MvPolynomial.shift a' (nd.polynomial 0) = P' * D' := by
        rw [hN, map_mul]
      have hrec := backSubVal_eq_homogeneousComponent (d := d) hNS hD'0
        (hom.eval (arithInterpretationWith F C) X)
        (fun e => by rw [hhom 0 e]; exact congrArg (homogeneousComponent e.val) hndS0)
        (fun e => by rw [hhom 1 e]; exact congrArg (homogeneousComponent e.val) hndS1)
      calc ∑ e : Fin (d + 1), backSubVal d (C (D'.coeff 0)⁻¹) _ e.val
          = ∑ e : Fin (d + 1), homogeneousComponent e.val P' :=
            Finset.sum_congr rfl fun e _ => hrec e.val (Nat.lt_succ_iff.mp e.isLt)
        _ = ∑ e ∈ Finset.range (d + 1), homogeneousComponent e P' :=
            (Finset.sum_range fun e => homogeneousComponent e P').symm
        _ = ∑ e ∈ Finset.range (P'.totalDegree + 1), homogeneousComponent e P' := by
            have hP'd : P'.totalDegree ≤ d := (totalDegree_shift_le a' P).trans hd
            refine (Finset.sum_subset (Finset.range_mono (by omega)) fun e _ he => ?_).symm
            exact homogeneousComponent_eq_zero e P' (by simp only [Finset.mem_range] at he; omega)
        _ = P' := sum_homogeneousComponent P'
    rw [show c' = (bs.comp hom).comp (shiftCircuitOn U fun i => -a i) from rfl,
      polynomial_comp_shiftCircuitOn, hbs_hom]
    have hneg : (fun i => if i ∈ U then -a i else (0 : F)) = fun i => -a' i := by
      funext i; dsimp only [a']; split_ifs <;> simp
    rw [hneg, MvPolynomial.shift_neg_shift]

/-- Intermediate step, after [Strassen1973b], and not the cited division-elimination theorem
itself: single-output (`m = 1`), total-gate elimination over any field `F` admitting a finite
subset `S` with `2 ^ c.size < S.card`. Every division-valid circuit
`c : Circuit (arithDivSignature F) n 1` computing a polynomial `P` of total degree at most `d` has
an equivalent division-free circuit of total gate count at most `76 * (c.size + 1) * (d + 1) ^ 2`
(counting constants, additions, and multiplications rather than multi-output or nonscalar cost;
independent of `n`, including `d = 0` and `n = 0`). -/
theorem Circuit.exists_divFree_of_finset {F : Type u} [Field F] {n d : ℕ}
    (c : Circuit (arithDivSignature F) n 1) (hv : c.IsDivisionValid)
    {P : MvPolynomial (Fin n) F}
    (hP : c.rationalFunction 0 =
      algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) P)
    (hd : P.totalDegree ≤ d) {S : Finset F} (hS : 2 ^ c.size < S.card) :
    ∃ c' : Circuit (arithSignature F) n 1,
      c'.size ≤ 76 * (c.size + 1) * (d + 1) ^ 2 ∧ c'.polynomial 0 = P := by
  obtain ⟨nd, hnd_sz, hDne, hrat, -, hDdeg⟩ := c.exists_numDen hv
  have hinj := IsFractionRing.injective (MvPolynomial (Fin n) F)
    (FractionRing (MvPolynomial (Fin n) F))
  have hN : nd.polynomial 0 = P * nd.polynomial 1 := by
    apply hinj
    rw [map_mul]
    have hDne' : algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F))
        (nd.polynomial 1) ≠ 0 := fun h0 => hDne (hinj (by rwa [map_zero]))
    exact (div_eq_iff hDne').mp (hrat.trans hP)
  obtain ⟨a, -, ha⟩ :=
    Cslib.ForMathlib.MvPolynomial.exists_eval_ne_zero_of_totalDegree_lt_card hDne
      (hDdeg.trans_lt hS)
  obtain ⟨c', hc'_sz, hc'⟩ := nd.exists_divFree_of_numDen_eval_ne_zero hN hd ha
  exact ⟨c', hc'_sz.trans (Nat.mul_le_mul_right _ (by omega)), hc'⟩

/-- Intermediate step, after [Strassen1973b], and not the cited division-elimination theorem
itself: single-output (`m = 1`), total-gate specialization of `Circuit.exists_divFree_of_finset` to
`S = Finset.univ` over a finite field `F` with `2 ^ c.size < Fintype.card F` (not a multi-output or
nonscalar-cost bound). -/
theorem Circuit.exists_divFree_of_fintype {F : Type u} [Field F] [Fintype F] {n d : ℕ}
    (c : Circuit (arithDivSignature F) n 1) (hv : c.IsDivisionValid)
    {P : MvPolynomial (Fin n) F}
    (hP : c.rationalFunction 0 =
      algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) P)
    (hd : P.totalDegree ≤ d) (hcard : 2 ^ c.size < Fintype.card F) :
    ∃ c' : Circuit (arithSignature F) n 1,
      c'.size ≤ 76 * (c.size + 1) * (d + 1) ^ 2 ∧ c'.polynomial 0 = P :=
  c.exists_divFree_of_finset hv hP hd (S := Finset.univ) (by simpa using hcard)

/-- Intermediate step, after [Strassen1973b], and not the cited division-elimination theorem
itself: single-output (`m = 1`), total-gate elimination over any infinite field `F` (`[Infinite F]`,
including every characteristic-zero field). Every division-valid single-output circuit `c`
computing a polynomial `P` of total degree at most `d` has an equivalent division-free circuit of
total gate count at most `76 * (c.size + 1) * (d + 1) ^ 2` (counting constants, additions, and
multiplications rather than multi-output or nonscalar cost; independent of `n`, including `d = 0`
and `n = 0`). -/
theorem Circuit.exists_divFree_of_infinite {F : Type u} [Field F] [Infinite F] {n d : ℕ}
    (c : Circuit (arithDivSignature F) n 1) (hv : c.IsDivisionValid)
    {P : MvPolynomial (Fin n) F}
    (hP : c.rationalFunction 0 =
      algebraMap (MvPolynomial (Fin n) F) (FractionRing (MvPolynomial (Fin n) F)) P)
    (hd : P.totalDegree ≤ d) :
    ∃ c' : Circuit (arithSignature F) n 1,
      c'.size ≤ 76 * (c.size + 1) * (d + 1) ^ 2 ∧ c'.polynomial 0 = P := by
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq F (2 ^ c.size + 1)
  exact c.exists_divFree_of_finset hv hP hd (S := S) (by omega)

end Strassen

/-! ### `VPDiv` and `VPDiv = VP` over infinite fields -/

namespace Arithmetic

/-- The class `VPDiv F` of p-families over a field `F` computed as formal rational functions by
polynomial-size division-valid arithmetic circuits with division (with unrestricted constants from
`F`). -/
@[expose] def VPDiv (F : Type u) [Field F] : Set (PolynomialFamily F) :=
  {f | f.IsPFamily ∧ ∃ c : ∀ n, Circuit (arithDivSignature F) (f.vars n) 1,
    PolynomiallyBounded (fun n => (c n).size) ∧
    (∀ n, (c n).IsDivisionValid) ∧
    ∀ n, (c n).rationalFunction 0 =
      algebraMap (MvPolynomial (Fin (f.vars n)) F)
        (FractionRing (MvPolynomial (Fin (f.vars n)) F)) (f.poly n)}

/-- Intermediate step, after [Strassen1973b], and not the cited division-elimination theorem
itself: `VPDiv F = VP F` for every infinite field `F` (`[Infinite F]`, in particular every field of
characteristic zero), using single-output (`m = 1`), total-gate, division-valid circuits with
unrestricted constants from `F`. Finite-field `VPDiv F = VP F` is outside this theorem. -/
theorem VPDiv_eq_VP (F : Type u) [Field F] [Infinite F] : VPDiv F = VP F := by
  ext f
  constructor
  · rintro ⟨hf, c, hsz, hv, hpoly⟩
    choose c' hc'_sz hc' using fun n =>
      (c n).exists_divFree_of_infinite (hv n) (hpoly n) le_rfl
    have hdeg := hf.2
    refine ⟨hf, c', (show PolynomiallyBounded fun n =>
      76 * ((c n).size + 1) * ((f.poly n).totalDegree + 1) ^ 2 by fun_prop).mono_of_le hc'_sz,
      hc'⟩
  · rintro ⟨hf, c, hsz, hpoly⟩
    refine ⟨hf, fun n => (c n).mapOp ArithDivOp.ofArith,
      by simpa only [Circuit.size_mapOp] using hsz,
      fun n => (c n).isDivisionValid_mapOp_ofArith,
      fun n => by rw [Circuit.rationalFunction_mapOp_ofArith, hpoly n]⟩

end Arithmetic

end Cslib.Circuits
