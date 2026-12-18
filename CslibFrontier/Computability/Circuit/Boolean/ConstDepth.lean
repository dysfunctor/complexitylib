/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.MapOp
public import Cslib.Computability.Languages.Slice
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Computability.Circuit.SimulationDepth

/-!
# Constant-depth circuit classes

`ConstDepth I` is the class of languages decided, at every input length, by circuits over the
Boolean basis `I` of polynomially bounded size and constant depth. AC⁰
[Arora and Barak, Section 6.7.1][AroraBarak09], AC⁰[q] [Arora and Barak, Section 14.2][AroraBarak09]
and TC⁰ [Vollmer, Chapter 4][Vollmer1999] are this class for their bases. A map of bases that keeps
the meaning of every operation embeds the classes (`ConstDepth.mono`), and so does a basis computing
every operation of another with a bounded number of gates in bounded depth
(`ConstDepth.subset_of_simulation`).

The depth of a circuit counts every gate on a path, and its size counts every gate (cslib's
`Circuit.depth` and `Circuit.size`); for a constant-depth class with polynomial size, the
convention does not matter.

## Main definitions

* `Cslib.Circuits.Boolean.DepthClass`: the languages decided by circuits over a basis of
  polynomially bounded size and depth `O(D n)`.
* `Cslib.Circuits.Boolean.ConstDepth`: the case of constant depth.
* `Cslib.Circuits.Boolean.ConstDepthAt`: constant-depth circuits of depth at most `d`.

## Main results

* `Cslib.Circuits.Boolean.DepthClass.mono`: a map of bases keeping the meaning of operations
  embeds the classes.
* `Cslib.Circuits.Boolean.DepthClass.subset_of_simulation`: so does a simulation of every operation
  in bounded size and depth.
* `Cslib.Circuits.Boolean.DepthClass.eq_add_one`: shifting a depth envelope by `1` does not change
  the class.
* `Cslib.Circuits.Boolean.iUnion_constDepthAt`: `⋃ d, ConstDepthAt I d = ConstDepth I`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [H. Vollmer, *Introduction to Circuit Complexity*][Vollmer1999]
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

variable {σ τ : Signature}

/-- The languages over `Bool` decided, at every input length `n`, by circuits over the basis `I` of
polynomially bounded size and depth at most `c * D n + c` for a constant `c`. The additive `+ c`
term ensures that depth envelopes vanishing at small input lengths (such as `Nat.log 2` at
`n = 0, 1`) permit constant-depth circuits instead of forcing depth `0`. -/
def DepthClass (I : Interpretation σ Bool) (D : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ (c : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit σ n 1, C.Computes I (single (L.slice n)) ∧ C.depth ≤ c * D n + c ∧ C.size ≤ s n}

namespace DepthClass

variable {I : Interpretation σ Bool} {D D' : ℕ → ℕ}

/-- **A map of bases keeping the meaning of every operation embeds the classes**: translate the
circuits gate by gate. -/
theorem mono (φ : σ.Hom τ) {J : Interpretation τ Bool} [φ.Preserves I J] :
    DepthClass I D ⊆ DepthClass J D := by
  rintro L ⟨c, s, hs, hC⟩
  refine ⟨c, s, hs, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  exact ⟨C.mapOp φ, hCc.mapOp, by simpa using hCd, by simpa using hCs⟩

/-- **A simulation in bounded size and depth embeds the classes**: if every operation of `I` is
computed under `J` by a circuit of at most `b` gates and depth at most `c`, replacing every gate by
its circuit multiplies sizes by at most `b` and depths by at most `c`. -/
theorem subset_of_simulation {J : Interpretation τ Bool} {b c : ℕ}
    (h : ∀ op, ∃ C : Circuit τ (σ.Arity op) 1,
      C.Computes J (single (I op)) ∧ C.size ≤ b ∧ C.depth ≤ c) :
    DepthClass I D ⊆ DepthClass J D := by
  rintro L ⟨k, s, hs, hC⟩
  refine ⟨c * k, fun n => b * s n, by fun_prop, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  obtain ⟨C', he, hsize, hdepth⟩ := C.exists_simulation_depth_le (fun _ => b) (fun _ => c) h
  refine ⟨C', fun x => (congrFun he x).trans (hCc x), ?_, ?_⟩
  · calc C'.depth ≤ c * C.depth := hdepth.trans (C.depthWith_le_mul_depth fun _ => le_rfl)
      _ ≤ c * (k * D n + k) := Nat.mul_le_mul_left c hCd
      _ = c * k * D n + c * k := by rw [Nat.mul_add, mul_assoc]
  · exact hsize.trans ((C.program.cost_const b).trans_le (Nat.mul_le_mul_left b hCs))

/-- A depth envelope bounded by an affine function `a * D' n + b` gives a subclass. -/
theorem mono_of_le_mul_add {a b : ℕ} (h : ∀ n, D n ≤ a * D' n + b) :
    DepthClass I D ⊆ DepthClass I D' := by
  rintro L ⟨c, s, hs, hC⟩
  refine ⟨c * (a + b + 1), s, hs, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  refine ⟨C, hCc, ?_, hCs⟩
  have h1 : c * a * D' n ≤ c * (a + b + 1) * D' n :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c (by omega))
  have h2 : c * b + c ≤ c * (a + b + 1) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  calc C.depth ≤ c * D n + c := hCd
    _ ≤ c * (a * D' n + b) + c := Nat.add_le_add_right (Nat.mul_le_mul_left c (h n)) c
    _ = c * a * D' n + (c * b + c) := by rw [Nat.mul_add, ← mul_assoc, Nat.add_assoc]
    _ ≤ c * (a + b + 1) * D' n + c * (a + b + 1) := Nat.add_le_add h1 h2

/-- A larger depth envelope gives a larger class. -/
theorem mono_depth (h : ∀ n, D n ≤ D' n) : DepthClass I D ⊆ DepthClass I D' := by
  rintro L ⟨c, s, hs, hC⟩
  refine ⟨c, s, hs, fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC n
  exact ⟨C, hCc, hCd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (h n)) c), hCs⟩

/-- Shifting a depth envelope by `1` does not change `DepthClass`; in particular, `Nat.log 2` and
`fun n => Nat.log 2 n + 1` define the same class. -/
theorem eq_add_one (I : Interpretation σ Bool) (D : ℕ → ℕ) :
    DepthClass I (fun n => D n + 1) = DepthClass I D :=
  Set.Subset.antisymm
    (mono_of_le_mul_add (a := 1) (b := 1) fun n => by rw [one_mul])
    (mono_depth fun n => Nat.le_succ (D n))

/-- When the depth envelope is everywhere positive (`1 ≤ D n`), the additive `+ c` term is absorbed
into the multiplicative constant (`c * D n + c ≤ (2 * c) * D n`). -/
theorem mem_iff_mul {L : Language Bool} (hD : ∀ n, 1 ≤ D n) :
    L ∈ DepthClass I D ↔ ∃ (c : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
      ∃ C : Circuit σ n 1, C.Computes I (single (L.slice n)) ∧ C.depth ≤ c * D n ∧
        C.size ≤ s n := by
  constructor
  · rintro ⟨c, s, hs, hC⟩
    refine ⟨2 * c, s, hs, fun n => ?_⟩
    obtain ⟨C, hCc, hCd, hCs⟩ := hC n
    refine ⟨C, hCc, hCd.trans ?_, hCs⟩
    have h1 : c ≤ c * D n := Nat.le_mul_of_pos_right c (hD n)
    rw [Nat.two_mul, Nat.add_mul]
    omega
  · rintro ⟨c, s, hs, hC⟩
    refine ⟨c, s, hs, fun n => ?_⟩
    obtain ⟨C, hCc, hCd, hCs⟩ := hC n
    exact ⟨C, hCc, hCd.trans (Nat.le_add_right _ _), hCs⟩

end DepthClass

/-- The languages over `Bool` decided, at every input length, by circuits over the basis `I` of
polynomially bounded size and constant depth. -/
def ConstDepth (I : Interpretation σ Bool) : Set (Language Bool) :=
  DepthClass I fun _ => 1

namespace ConstDepth

variable {I : Interpretation σ Bool} {L : Language Bool}

/-- Membership in `ConstDepth I`: a depth bound and a polynomial size bound, and circuits for every
slice within them. -/
theorem mem_iff : L ∈ ConstDepth I ↔ ∃ (d : ℕ) (s : ℕ → ℕ), PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit σ n 1, C.Computes I (single (L.slice n)) ∧ C.depth ≤ d ∧ C.size ≤ s n := by
  simpa only [ConstDepth, mul_one] using
    DepthClass.mem_iff_mul (I := I) (D := fun _ => 1) fun _ => le_rfl

/-- **A map of bases keeping the meaning of every operation embeds the classes.** -/
theorem mono (φ : σ.Hom τ) {J : Interpretation τ Bool} [φ.Preserves I J] :
    ConstDepth I ⊆ ConstDepth J :=
  DepthClass.mono φ

/-- **A simulation in bounded size and depth embeds the classes**: if every operation of `I` is
computed under `J` by a circuit of at most `b` gates and depth at most `c`. -/
theorem subset_of_simulation {J : Interpretation τ Bool} {b c : ℕ}
    (h : ∀ op, ∃ C : Circuit τ (σ.Arity op) 1,
      C.Computes J (single (I op)) ∧ C.size ≤ b ∧ C.depth ≤ c) :
    ConstDepth I ⊆ ConstDepth J :=
  DepthClass.subset_of_simulation h

end ConstDepth

/-- Languages decided at every input length by circuits over `I` of depth at most `d` and
polynomially bounded gate count. -/
def ConstDepthAt (I : Interpretation σ Bool) (d : ℕ) : Set (Language Bool) :=
  {L | ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
    ∃ C : Circuit σ n 1, C.Computes I (single (L.slice n)) ∧ C.depth ≤ d ∧ C.size ≤ s n}

/-- `⋃ d, ConstDepthAt I d = ConstDepth I`. -/
theorem iUnion_constDepthAt (I : Interpretation σ Bool) :
    (⋃ d, ConstDepthAt I d) = ConstDepth I := by
  ext L
  simp only [Set.mem_iUnion, ConstDepthAt, ConstDepth.mem_iff, Set.mem_ofPred_eq]

end Cslib.Circuits.Boolean
