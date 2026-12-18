/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear
public import CslibFrontier.Computability.Circuit.Pi
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.Data.MvPolynomial.LowestComponent

/-!
# Homogeneous components of arithmetic circuits

An arithmetic circuit with `s` gates gives, for every `d`, a circuit with at most `1 + 3 (d + 1)² s`
gates computing the homogeneous components of degree `d` of its outputs
(`Cslib.Circuits.Circuit.exists_homogeneousComponent`). This adapts the homogeneous-component
technique of [Strassen, Section 1, p. 184][Strassen1973b], which truncates to homogeneous components
while eliminating divisions over an infinite field, with linear operations free. Here the circuit is
division-free over a commutative semiring, and constants, additions and multiplications all count as
gates, which gives the exact bound above. Each wire is replaced by `d + 1` wires carrying its
components of degrees `0, …, d`. An input `x_i` has the components `0, x_i, 0, …`; a constant `c`
has `c, 0, …`; the components of a sum are the sums of the components; and the component of degree
`e` of a product is `∑_{a ≤ e} u_a v_{e - a}`, which costs at most `2 e + 3` gates. One extra gate
holds `0`.

The components of a wire are reached only by inputs reaching that wire, and the products of a
multiplication's block multiply components of its two arguments. So homogenization keeps a circuit
syntactically multilinear
(`Cslib.Circuits.Circuit.IsSyntacticallyMultilinear.exists_homogeneousComponent`), as the proof of
Corollary 6 of the manuscript of #8623 uses [Anonymous, Section 11][Anonymous2026MonotoneCNF].

For `ComputedWithin`, which counts the inputs as well, the component of degree `d` of a polynomial
computed within `s` nodes is computed within `1 + 3 (d + 1)² s` nodes
(`Cslib.Circuits.Arithmetic.ComputedWithin.homogeneousComponent`).

## Main results

* `Cslib.Circuits.Circuit.exists_homogeneousComponent`: homogenization of a circuit.
* `Cslib.Circuits.Circuit.exists_homogeneousComponents`: simultaneous homogenization of all
  degrees `0, …, d` of every output.
* `Cslib.Circuits.Circuit.IsSyntacticallyMultilinear.exists_homogeneousComponent`: homogenization
  keeps syntactic multilinearity.
* `Cslib.Circuits.Arithmetic.ComputedWithin.homogeneousComponent`: the same for `ComputedWithin`.

## References

* [V. Strassen, *Vermeidung von Divisionen*, Section 1][Strassen1973b]
* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 11][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.Circuits

open MvPolynomial

variable {K : Type*} [CommSemiring K] {n : ℕ}

/-! ### Small circuits -/

/-- The sum of two single-output circuits on the same inputs. -/
private def addC (c₁ c₂ : Circuit (arithSignature K) n 1) : Circuit (arithSignature K) n 1 :=
  (Circuit.oneGate (σ := arithSignature K) ArithOp.add ![0, 1]).comp (Circuit.pi ![c₁, c₂])

omit [CommSemiring K] in
private theorem size_addC (c₁ c₂ : Circuit (arithSignature K) n 1) :
    (addC c₁ c₂).size = c₁.size + c₂.size + 1 := by
  simp [addC, Fin.sum_univ_two]

omit [CommSemiring K] in
private theorem eval_addC {A : Type*} [Add A] [Mul A] (φ : K → A)
    (c₁ c₂ : Circuit (arithSignature K) n 1) (x : Fin n → A) :
    (addC c₁ c₂).eval (arithInterpretationWith K φ) x 0 =
      c₁.eval (arithInterpretationWith K φ) x 0 + c₂.eval (arithInterpretationWith K φ) x 0 := by
  simp [addC, arithInterpretationWith]

/-- The product of two inputs. -/
private def mulC (i j : Fin n) : Circuit (arithSignature K) n 1 :=
  Circuit.oneGate (σ := arithSignature K) ArithOp.mul ![i, j]

omit [CommSemiring K] in
private theorem eval_mulC {A : Type*} [Add A] [Mul A] (φ : K → A) (i j : Fin n) (x : Fin n → A) :
    (mulC (K := K) i j).eval (arithInterpretationWith K φ) x 0 = x i * x j := by
  simp [mulC, arithInterpretationWith]

/-- A constant. -/
private def constC (a : K) : Circuit (arithSignature K) n 1 :=
  Circuit.oneGate (σ := arithSignature K) (ArithOp.const a) Fin.elim0

omit [CommSemiring K] in
private theorem eval_constC {A : Type*} [Add A] [Mul A] (φ : K → A) (a : K) (x : Fin n → A) :
    (constC (n := n) a).eval (arithInterpretationWith K φ) x 0 = φ a := by
  simp [constC, arithInterpretationWith]

/-- The sum of the products `x (f a).1 * x (f a).2` over `a < k`. -/
private def sumProdC : (k : ℕ) → (Fin k → Fin n × Fin n) → Circuit (arithSignature K) n 1
  | 0, _ => constC 0
  | k + 1, f => addC (sumProdC k (f ∘ Fin.castSucc)) (mulC (f (Fin.last k)).1 (f (Fin.last k)).2)

private theorem size_sumProdC : ∀ (k : ℕ) (f : Fin k → Fin n × Fin n),
    (sumProdC (K := K) k f).size = 2 * k + 1
  | 0, _ => by simp [sumProdC, constC]
  | k + 1, f => by
    rw [sumProdC, size_addC, size_sumProdC k]
    simp [mulC]
    omega

private theorem eval_sumProdC {A : Type*} [CommSemiring A] (φ : K →+* A) :
    ∀ (k : ℕ) (f : Fin k → Fin n × Fin n) (x : Fin n → A),
      (sumProdC k f).eval (arithInterpretationWith K φ) x 0 = ∑ a, x (f a).1 * x (f a).2
  | 0, _, x => by simp [sumProdC, eval_constC]
  | k + 1, f, x => by
    rw [sumProdC, eval_addC, eval_sumProdC φ k, eval_mulC, Fin.sum_univ_castSucc]
    rfl

/-! ### The block replacing one gate -/

/-- The input of a block carrying the component of degree `e` of argument `a`. -/
private def idx (D : ℕ) (a : Fin 2) (e : Fin (D + 1)) : Fin (2 * (D + 1) + 1) :=
  Fin.castSucc (finProdFinEquiv (a, e))

/-- The circuit computing the components of degrees `0, …, D` of the value of a gate from those of
its arguments, which it reads at `idx D a e`, and a zero, which it reads at the last input. -/
private def block (D : ℕ) : ArithOp K → Circuit (arithSignature K) (2 * (D + 1) + 1) (D + 1)
  | .add => Circuit.pi fun e =>
      Circuit.oneGate (σ := arithSignature K) ArithOp.add ![idx D 0 e, idx D 1 e]
  | .mul => Circuit.pi fun e =>
      sumProdC (e + 1) fun a => (idx D 0 ⟨a, by omega⟩, idx D 1 ⟨e - a, by omega⟩)
  | .const c => Circuit.pi fun e =>
      if (e : ℕ) = 0 then constC c else Circuit.wiring _ ![Fin.last _]

private theorem size_block_le (D : ℕ) (op : ArithOp K) : (block D op).size ≤ 3 * (D + 1) ^ 2 := by
  cases op with
  | add =>
    simp only [block, Circuit.size_pi, Circuit.size_oneGate, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    nlinarith
  | mul =>
    simp only [block, Circuit.size_pi, size_sumProdC]
    calc ∑ e : Fin (D + 1), (2 * ((e : ℕ) + 1) + 1) ≤ ∑ _e : Fin (D + 1), (2 * (D + 1) + 1) :=
          Finset.sum_le_sum fun e _ => by have := e.isLt; omega
      _ = (D + 1) * (2 * (D + 1) + 1) := by simp
      _ ≤ 3 * (D + 1) ^ 2 := by nlinarith
  | const c =>
    simp only [block, Circuit.size_pi]
    calc ∑ e : Fin (D + 1), (if (e : ℕ) = 0 then constC (n := 2 * (D + 1) + 1) c
            else Circuit.wiring (arithSignature K) ![Fin.last _]).size
        ≤ ∑ _e : Fin (D + 1), 1 := Finset.sum_le_sum fun e _ => by
          split_ifs <;> simp [constC]
      _ = D + 1 := by simp
      _ ≤ 3 * (D + 1) ^ 2 := by nlinarith

variable {R : Type*} [CommSemiring R] (φ : K →+* R) (D : ℕ) (v : Fin (2 * (D + 1) + 1) → R)
  (e : Fin (D + 1))

private theorem eval_block_add :
    (block D .add).eval (arithInterpretationWith K φ) v e = v (idx D 0 e) + v (idx D 1 e) := by
  simp [block, arithInterpretationWith]

private theorem eval_block_mul : (block D .mul).eval (arithInterpretationWith K φ) v e =
    ∑ a : Fin (e + 1), v (idx D 0 ⟨a, by omega⟩) * v (idx D 1 ⟨e - a, by omega⟩) := by
  simp only [block, Circuit.eval_pi]
  exact eval_sumProdC φ _ _ v

private theorem eval_block_const (c : K) :
    (block D (.const c)).eval (arithInterpretationWith K φ) v e =
      if (e : ℕ) = 0 then φ c else v (Fin.last _) := by
  simp only [block, Circuit.eval_pi]
  split_ifs
  · exact eval_constC _ c v
  · simp

/-! ### Syntactic multilinearity of the blocks -/

section Supports

variable {ν : ℕ}

omit [CommSemiring K] in
private theorem decomposesOver_addC {k : ℕ} (c₁ c₂ : Circuit (arithSignature K) k 1)
    (S : Fin k → Finset (Fin ν)) (h₁ : c₁.program.DecomposesOver (· = .mul) S)
    (h₂ : c₂.program.DecomposesOver (· = .mul) S) :
    (addC c₁ c₂).program.DecomposesOver (· = .mul) S := by
  refine (Circuit.decomposesOver_comp _ _ _ _).2
    ⟨(Circuit.decomposesOver_pi _ S _).2 fun j => ?_,
      (Circuit.decomposesOver_oneGate _ _ _ _).2 fun h => by cases h⟩
  fin_cases j
  exacts [h₁, h₂]

private theorem decomposesOver_sumProdC {k : ℕ} (S : Fin k → Finset (Fin ν)) :
    ∀ (j : ℕ) (f : Fin j → Fin k × Fin k), (∀ a, Disjoint (S (f a).1) (S (f a).2)) →
      (sumProdC (K := K) j f).program.DecomposesOver (· = .mul) S
  | 0, _, _ => (Circuit.decomposesOver_oneGate _ _ _ _).2 fun h => by cases h
  | j + 1, f, h => by
    refine decomposesOver_addC _ _ S (decomposesOver_sumProdC S j _ fun a => h _)
      ((Circuit.decomposesOver_oneGate _ _ _ S).2 fun _ a b hab => ?_)
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact h (Fin.last j)
    · exact (h (Fin.last j)).symm
    · exact absurd rfl hab

/-- A block decomposes over supports in which the components of the two arguments of a
multiplication are disjoint. -/
private theorem decomposesOver_block (D : ℕ) (op : ArithOp K)
    (S : Fin (2 * (D + 1) + 1) → Finset (Fin ν))
    (h : op = .mul → ∀ a b : Fin (D + 1), Disjoint (S (idx D 0 a)) (S (idx D 1 b))) :
    (block D op).program.DecomposesOver (· = .mul) S := by
  cases op with
  | add =>
    exact (Circuit.decomposesOver_pi _ S _).2 fun e =>
      (Circuit.decomposesOver_oneGate _ _ _ S).2 fun h => by cases h
  | mul =>
    exact (Circuit.decomposesOver_pi _ S _).2 fun e =>
      decomposesOver_sumProdC S _ _ fun a => h rfl _ _
  | const c =>
    refine (Circuit.decomposesOver_pi _ S _).2 fun e => ?_
    by_cases he : (e : ℕ) = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
      exact (Circuit.decomposesOver_oneGate (σ := arithSignature K) (ArithOp.const c) _
        (· = .mul) S).2 fun h => by cases h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false he)]
      simp

end Supports

/-! ### Homogenization -/

/-- **Homogenization of a program.** For every program with `g` gates there are a program with at
most `1 + 3 (D + 1)² g` gates on the same inputs and, for every wire `w` and `e ≤ D`, a wire of the
new program carrying the component of degree `e` of the polynomial at `w`. The new wires are
reached only by inputs reaching `w`, and the new program is syntactically multilinear when the old
one is. -/
private theorem exists_homogenize (D : ℕ) : ∀ {g : ℕ} (p : Program (arithSignature K) n g),
    ∃ (g' : ℕ) (q : Program (arithSignature K) n g') (comp : Wire n g → Fin (D + 1) → Wire n g')
      (z : Wire n g'), g' ≤ 1 + 3 * (D + 1) ^ 2 * g ∧
      q.trace (arithInterpretationWith K C) X z = 0 ∧
      (∀ w e, q.trace (arithInterpretationWith K C) X (comp w e) =
        homogeneousComponent e (p.trace (arithInterpretationWith K C) (X : Fin n → _) w)) ∧
      q.wireSupport z = ∅ ∧ (∀ w e, q.wireSupport (comp w e) ⊆ p.wireSupport w) ∧
      (p.IsDecomposableAt (· = .mul) → q.IsDecomposableAt (· = .mul))
  | _, .empty => by
    have hz0 : ((Program.empty : Program (arithSignature K) n 0).gate
        ⟨ArithOp.const 0, Fin.elim0⟩).wireSupport (.gate 0) = ∅ := by
      change (Program.gate _ _).wireSupport (.gate (Fin.last 0)) = ∅
      rw [Program.wireSupport_gate_last]
      simp [Line.inputSupport]
    refine ⟨1, (Program.empty : Program (arithSignature K) n 0).gate ⟨ArithOp.const 0, Fin.elim0⟩,
      fun w e => match w with
        | .input i => if (e : ℕ) = 1 then .input i else .gate 0
        | .gate j => j.elim0, .gate 0, by omega, ?_, ?_, hz0, ?_, fun _ => ?_⟩
    · change C 0 = 0
      exact C_0
    · intro w e
      cases w with
      | input i =>
        dsimp only
        rw [Program.trace_input, homogeneousComponent_of_mem (isHomogeneous_X K i)]
        by_cases he : (e : ℕ) = 1
        · simp only [he, ↓reduceIte, Program.trace_input]
        · simp only [he, ↓reduceIte]
          change C 0 = 0
          exact C_0
      | gate j => exact j.elim0
    · intro w e
      cases w with
      | input i =>
        dsimp only
        split_ifs
        · simp
        · rw [hz0]
          exact Finset.empty_subset _
      | gate j => exact j.elim0
    · simp [Program.isDecomposableAt_gate_iff]
  | _, @Program.gate _ _ g p line => by
    obtain ⟨g', q, comp, z, hg, hz, hcomp, hz0, hsub, hdec⟩ := exists_homogenize D p
    obtain ⟨op, ws⟩ := line
    set I := arithInterpretationWith K (C : K →+* MvPolynomial (Fin n) K)
    set P := p.trace I (X : Fin n → MvPolynomial (Fin n) K)
    -- the wires feeding the block: the components of the arguments, then the zero
    let feed : Fin (2 * (D + 1) + 1) → Wire n g' := match op, ws with
      | .add, ws => Fin.lastCases z fun i => comp (ws (finProdFinEquiv.symm i).1)
          (finProdFinEquiv.symm i).2
      | .mul, ws => Fin.lastCases z fun i => comp (ws (finProdFinEquiv.symm i).1)
          (finProdFinEquiv.symm i).2
      | .const _, _ => fun _ => z
    -- the new gate's components are the outputs of the block
    have hval : ∀ e, (block D op).eval I (fun i => q.trace I X (feed i)) e =
        homogeneousComponent e ((Program.gate p ⟨op, ws⟩).trace I X (.gate (Fin.last g))) := by
      intro e
      have hlast : (Program.gate p ⟨op, ws⟩).trace I X (.gate (Fin.last g)) =
          I op (P ∘ ws) := by
        change (Program.gate p ⟨op, ws⟩).eval I X (Fin.last g) = _
        rw [Program.eval_gate_last]
        rfl
      rw [hlast]
      have harg : ∀ (h2 : ArithOp.arity K op = 2) (a : Fin 2) (b : Fin (D + 1)),
          q.trace I X (feed (idx D a b)) =
            homogeneousComponent b (P (ws (Fin.cast h2.symm a))) := by
        intro h2 a b
        cases op with
        | add =>
          simp only [feed, idx, Fin.lastCases_castSucc, Equiv.symm_apply_apply, Fin.cast_eq_self]
          exact hcomp _ _
        | mul =>
          simp only [feed, idx, Fin.lastCases_castSucc, Equiv.symm_apply_apply, Fin.cast_eq_self]
          exact hcomp _ _
        | const c => exact absurd h2 (by simp [ArithOp.arity])
      cases op with
      | add =>
        rw [eval_block_add, harg rfl, harg rfl]
        simp [I, map_add]
      | mul =>
        rw [eval_block_mul]
        simp only [harg rfl]
        change _ = homogeneousComponent e (P (ws 0) * P (ws 1))
        rw [homogeneousComponent_mul_eq_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => homogeneousComponent a (P (ws 0)) * homogeneousComponent b (P (ws 1))),
          Finset.sum_range]
        rfl
      | const c =>
        rw [eval_block_const]
        change _ = homogeneousComponent e (C c)
        rw [homogeneousComponent_of_mem (isHomogeneous_C (Fin n) c)]
        by_cases he : (e : ℕ) = 0
        · simp only [he, ↓reduceIte]
        · simp only [he, ↓reduceIte]
          exact hz
    -- the wires feeding the block are reached only by inputs of the arguments
    have hfeed : ∀ i, q.wireSupport (feed i) ⊆
        (Line.mk op ws : Line (arithSignature K) n g).inputSupport p.wireSupport := by
      intro i
      cases op with
      | add | mul =>
        induction i using Fin.lastCases with
        | last => simp only [feed, Fin.lastCases_last, hz0, Finset.empty_subset]
        | cast i =>
          simp only [feed, Fin.lastCases_castSucc]
          exact (hsub _ _).trans (Finset.subset_biUnion_of_mem (fun a => p.wireSupport (ws a))
            (Finset.mem_univ _))
      | const c => simp only [feed, hz0, Finset.empty_subset]
    set bs := (block D op).size
    refine ⟨g' + bs, q.append feed (block D op).program,
      fun w e => match w with
        | .input i => (comp (.input i) e).castAdd bs
        | .gate j => if h : (j : ℕ) < g then (comp (.gate ⟨j, h⟩) e).castAdd bs
            else Program.appendedWire feed ((block D op).outputs e),
      z.castAdd bs, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := size_block_le (K := K) D op
      nlinarith
    · rw [Program.trace_append_castAdd]
      exact hz
    · intro w e
      cases w with
      | input i =>
        simp only
        rw [Program.trace_append_castAdd, hcomp]
        rfl
      | gate j =>
        simp only
        split_ifs with h
        · rw [Program.trace_append_castAdd, hcomp]
          have hw : (Wire.gate j : Wire n (g + 1)) = (Wire.gate ⟨j, h⟩ : Wire n g).castSucc :=
            congrArg Wire.gate (Fin.ext rfl)
          rw [hw, Program.trace_gate_castSucc]
        · have hj : j = Fin.last g := Fin.ext (by have := j.isLt; simp; omega)
          subst hj
          rw [Program.trace_append_appendedWire]
          exact hval e
    · rw [Program.wireSupport_append_castAdd]
      exact hz0
    · intro w e
      cases w with
      | input i =>
        simp only
        rw [Program.wireSupport_append_castAdd]
        exact hsub _ _
      | gate j =>
        simp only
        split_ifs with h
        · rw [Program.wireSupport_append_castAdd]
          have hw : (Wire.gate j : Wire n (g + 1)) = (Wire.gate ⟨j, h⟩ : Wire n g).castSucc :=
            congrArg Wire.gate (Fin.ext rfl)
          rw [hw, Program.wireSupport_gate_castSucc]
          exact hsub _ _
        · have hj : j = Fin.last g := Fin.ext (by have := j.isLt; simp; omega)
          subst hj
          rw [Program.wireSupport_append_appendedWire, Program.wireSupport_gate_last]
          exact Finset.biUnion_subset.2 fun i _ => hfeed i
    · intro hp
      rw [Program.isDecomposableAt_gate_iff] at hp
      rw [Program.isDecomposableAt_append_iff]
      refine ⟨hdec hp.1, decomposesOver_block D op _ fun hop a b => ?_⟩
      subst hop
      have hd := hp.2 rfl (show (0 : Fin 2) ≠ 1 by decide)
      simp only [feed, idx, Fin.lastCases_castSucc, Equiv.symm_apply_apply]
      exact Disjoint.mono (hsub _ _) (hsub _ _) hd

/-- **Homogenization**, adapting [Strassen, Section 1][Strassen1973b] to division-free circuits over
a commutative semiring in which constants, additions and multiplications all count. An arithmetic
circuit with `s` gates gives a circuit with at most `1 + 3 (d + 1)² s` gates computing the
homogeneous components of degree `d` of its outputs. -/
theorem Circuit.exists_homogeneousComponent {m : ℕ} (c : Circuit (arithSignature K) n m) (d : ℕ) :
    ∃ c' : Circuit (arithSignature K) n m, c'.size ≤ 1 + 3 * (d + 1) ^ 2 * c.size ∧
      ∀ j, c'.eval (arithInterpretationWith K C) X j =
        homogeneousComponent d (c.eval (arithInterpretationWith K C) X j) := by
  obtain ⟨g', q, comp, -, hg, -, hcomp, -⟩ := exists_homogenize d c.program
  exact ⟨⟨q, fun j => comp (c.outputs j) (Fin.last d)⟩, hg, fun j => hcomp _ _⟩

/-- **Simultaneous homogenization**, adapting [Strassen, Section 1][Strassen1973b]: an arithmetic
circuit with `s` gates and `m` outputs gives a single circuit with at most `1 + 3 (d + 1)² s`
gates outputting the homogeneous components of all degrees `0, …, d` of every output, indexed by
`finProdFinEquiv (j, e)`. -/
theorem Circuit.exists_homogeneousComponents {m : ℕ} (c : Circuit (arithSignature K) n m) (d : ℕ) :
    ∃ c' : Circuit (arithSignature K) n (m * (d + 1)),
      c'.size ≤ 1 + 3 * (d + 1) ^ 2 * c.size ∧
      ∀ (j : Fin m) (e : Fin (d + 1)),
        c'.eval (arithInterpretationWith K C) X (finProdFinEquiv (j, e)) =
          homogeneousComponent e (c.eval (arithInterpretationWith K C) X j) := by
  obtain ⟨g', q, comp, -, hg, -, hcomp, -⟩ := exists_homogenize d c.program
  refine ⟨⟨q, fun p =>
    let je := finProdFinEquiv.symm p
    comp (c.outputs je.1) je.2⟩, hg, fun j e => ?_⟩
  change q.trace (arithInterpretationWith K C) X
      (comp (c.outputs (finProdFinEquiv.symm (finProdFinEquiv (j, e))).1)
        (finProdFinEquiv.symm (finProdFinEquiv (j, e))).2) = _
  rw [Equiv.symm_apply_apply]
  exact hcomp (c.outputs j) e

/-- **Homogenization keeps syntactic multilinearity.** The circuit of
`Cslib.Circuits.Circuit.exists_homogeneousComponent` is syntactically multilinear when the original
circuit is: the components of a wire are reached only by inputs reaching that wire, so the
multiplications of components of the two arguments of a multiplication have disjoint scopes. -/
theorem Circuit.IsSyntacticallyMultilinear.exists_homogeneousComponent {m : ℕ}
    {c : Circuit (arithSignature K) n m} (hc : c.IsSyntacticallyMultilinear) (d : ℕ) :
    ∃ c' : Circuit (arithSignature K) n m, c'.IsSyntacticallyMultilinear ∧
      c'.size ≤ 1 + 3 * (d + 1) ^ 2 * c.size ∧
      ∀ j, c'.eval (arithInterpretationWith K C) X j =
        homogeneousComponent d (c.eval (arithInterpretationWith K C) X j) := by
  obtain ⟨g', q, comp, -, hg, -, hcomp, -, -, hdec⟩ := exists_homogenize d c.program
  exact ⟨⟨q, fun j => comp (c.outputs j) (Fin.last d)⟩, hdec hc, hg, fun j => hcomp _ _⟩

namespace Arithmetic

/-- **Homogenization for `ComputedWithin`.** The component of degree `d` of a polynomial computed
within `s` nodes is computed within `1 + 3 (d + 1)² s` nodes. -/
theorem ComputedWithin.homogeneousComponent {σ : Type*} {P : MvPolynomial σ K} {s : ℕ}
    (h : ComputedWithin P s) (d : ℕ) :
    ComputedWithin (MvPolynomial.homogeneousComponent d P) (1 + 3 * (d + 1) ^ 2 * s) := by
  obtain ⟨n, x, c, hs, rfl⟩ := h
  obtain ⟨c', hc', hval⟩ := c.exists_homogeneousComponent d
  refine ⟨n, x, c', ?_, ?_⟩
  · have : n ≤ 3 * (d + 1) ^ 2 * n := Nat.le_mul_of_pos_left n (by positivity)
    nlinarith
  · change MvPolynomial.rename x (c'.eval (arithInterpretationWith K C) X 0) = _
    rw [hval, rename_homogeneousComponent]
    rfl

end Arithmetic

end Cslib.Circuits
