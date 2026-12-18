/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace

/-!
# Logspace-uniform Boolean circuit families

A logspace-uniform family has one deterministic transducer that, given the input length in unary,
writes the circuit for that length. We use the native serialization in program order, with binary
wire numbers. This is the generator convention for logspace uniformity
[Arora and Barak][AroraBarak09], Definition 6.14. The transducer's logarithmic workspace already
implies that every circuit it writes has polynomial size.

## Main definitions

* `Circuit.IsLogspaceUniform` is the generator condition for a family with fixed output width.
* `LogspaceUniformAC`, `LogspaceUniformNC`, `LogspaceUniformACMod`, and `LogspaceUniformTC` use
  the same bases and depth bounds as `AC`, `NC`, `ACMod`, and `TC`.

## Main results

* `Circuit.IsLogspaceUniform.polynomiallyBounded_length` bounds the full circuit encoding.
* `LogspaceUniformDepthClass.subset_depthClass` embeds each logspace-uniform depth class in the
  corresponding nonuniform `DepthClass`.
* `LogspaceUniformDepthClass.mono_depth` enlarges a class along pointwise larger depth bounds.
-/

public section

namespace Cslib.Circuits

open Turing.MultiTapeTM

variable {σ : Signature} {encOp : σ.Op ↪ List Bool}

/-- A single logarithmic-space machine writes the native circuit, with binary wire numbers, on
input the length in unary. The number of outputs is fixed throughout the family. -/
@[expose] def Circuit.IsLogspaceUniform {m : ℕ} (encOp : σ.Op ↪ List Bool)
    (C : (n : ℕ) → Circuit σ n m) : Prop :=
  ComputableInLogSpace (fun n => (⟨n, C n⟩ : Σ n, Circuit σ n m)) encUnary
    (Circuit.encCircuit encOp m)

/-- The full serialization produced by a logspace-uniform family has polynomial length. -/
theorem Circuit.IsLogspaceUniform.polynomiallyBounded_length {m : ℕ}
    {C : (n : ℕ) → Circuit σ n m} (h : Circuit.IsLogspaceUniform encOp C) :
    PolynomiallyBounded fun n => (Circuit.encCircuit encOp m ⟨n, C n⟩).length := by
  obtain ⟨c, d, hlen⟩ := h.polyBounded_length.exists_le
  exact PolynomiallyBounded.of_forall_le c d fun n => by simpa using hlen n

/-- A logspace-uniform family has polynomially many gates, since the generator's output is
polynomially long and each gate contributes to the encoded length. -/
theorem Circuit.IsLogspaceUniform.polynomiallyBounded_size {m : ℕ} {C : (n : ℕ) → Circuit σ n m}
    (h : Circuit.IsLogspaceUniform encOp C) : PolynomiallyBounded fun n => (C n).size :=
  h.polynomiallyBounded_length.mono_of_le fun n => Circuit.size_le_length_encCircuit encOp ⟨n, C n⟩

namespace Boolean

/-- Languages decided by logspace-uniform circuits over the given encoded basis and of depth at
most a constant multiple of `D n`. The transducer bound supplies polynomial size. -/
@[expose] def LogspaceUniformDepthClass (I : Interpretation σ Bool) (encOp : σ.Op ↪ List Bool)
    (D : ℕ → ℕ) : Set (Language Bool) :=
  {L | ∃ (C : (n : ℕ) → Circuit σ n 1), Circuit.IsLogspaceUniform encOp C ∧ ∃ c, ∀ n,
    (C n).Computes I (single (L.slice n)) ∧ (C n).depth ≤ c * D n}

/-- Forgetting the generator gives a nonuniform family in `DepthClass I D`: polynomial size comes
from the logspace transducer, and `C.depth ≤ c * D n` implies `C.depth ≤ c * D n + c`. -/
theorem LogspaceUniformDepthClass.subset_depthClass {I : Interpretation σ Bool} {D : ℕ → ℕ} :
    LogspaceUniformDepthClass I encOp D ⊆ DepthClass I D := by
  rintro L ⟨C, hC, c, h⟩
  exact ⟨c, _, hC.polynomiallyBounded_size,
    fun n => ⟨C n, (h n).1, (h n).2.trans (Nat.le_add_right _ _), le_rfl⟩⟩

/-- Pointwise larger depth bounds enlarge `LogspaceUniformDepthClass`. -/
theorem LogspaceUniformDepthClass.mono_depth {I : Interpretation σ Bool} {D₁ D₂ : ℕ → ℕ}
    (hD : ∀ n, D₁ n ≤ D₂ n) :
    LogspaceUniformDepthClass I encOp D₁ ⊆ LogspaceUniformDepthClass I encOp D₂ := by
  rintro L ⟨C, hC, c, h⟩
  exact ⟨C, hC, c, fun n => ⟨(h n).1, (h n).2.trans (Nat.mul_le_mul_left c (hD n))⟩⟩

/-- Logspace-uniform ACⁱ, with unbounded fan-in and depth `O((log n) ^ i)`. -/
@[expose] def LogspaceUniformAC (i : ℕ) : Set (Language Bool) :=
  LogspaceUniformDepthClass Unbounded.interpretation Unbounded.encOp fun n =>
    (Nat.log 2 n + 1) ^ i

/-- Logspace-uniform NCⁱ, with the De Morgan basis of fan-in two and depth `O((log n) ^ i)`. -/
@[expose] def LogspaceUniformNC (i : ℕ) : Set (Language Bool) :=
  LogspaceUniformDepthClass interpretation Boolean.encOp fun n => (Nat.log 2 n + 1) ^ i

/-- Logspace-uniform ACⁱ[q], with unbounded fan-in `MOD_q` gates and depth `O((log n) ^ i)`.
(Note: moduli `q = 0` and `q = 1` are degenerate under `modGate q`; the intended
modular-counting regime is `q ≥ 2`.) -/
@[expose] def LogspaceUniformACMod (q i : ℕ) : Set (Language Bool) :=
  LogspaceUniformDepthClass (Unbounded.extInterpretation (modGate q)) Unbounded.encExtOp fun n =>
    (Nat.log 2 n + 1) ^ i

/-- Logspace-uniform TCⁱ, with unbounded fan-in majority gates and depth `O((log n) ^ i)`. -/
@[expose] def LogspaceUniformTC (i : ℕ) : Set (Language Bool) :=
  LogspaceUniformDepthClass (Unbounded.extInterpretation majority) Unbounded.encExtOp fun n =>
    (Nat.log 2 n + 1) ^ i

end Boolean

end Cslib.Circuits
