/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.CSR
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.Function
public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Algorithms.WordRAM.SparseLinearAlgebra.KrylovWiedemann.Algebra

/-!
# Word-RAM Machine Interface for Sparse Linear Algebra

This module defines the public Word-RAM calling conventions, input encodings, output decoders,
and closed-form instruction bounds shared by the deterministic single-projection Krylov step
(`ProjectedStep`) and the unconditional coordinate-adaptive Krylov solver (`AdaptiveSolver`).

## Main definitions

* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.spmvTime`,
  `projectedKrylovStepTime`, `adaptiveKrylovTime`: closed-form upper `WordRAM` instruction
  bounds.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.rStatus`, `rDeg`, `rOut`: public output register
  indices for `Data 32` machines.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.encodeAdaptiveInput`,
  `encodeProjectedKrylovInput`: contiguous `List ℕ` input encodings for `State.init` / `Data.init`.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.decodeProjectedKrylovStatus`,
  `decodeProjectedKrylovVec`, `decodeAdaptiveStatus`, `decodeAdaptiveDeg`, `decodeAdaptiveVec`,
  `decodeAdaptivePoly`: output word-list decoders.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.decodeVec`, `decodePoly`: in-memory decoders for
  `Data 32` machine states.

## Main results

* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.encodeAdaptiveInput_length`,
  `encodeProjectedKrylovInput_length`: exact encoded word lengths.
* `Cslib.Algorithms.WordRAM.SparseLinearAlgebra.inputFits_encodeAdaptiveInput`,
  `inputFits_encodeProjectedKrylovInput`: word-width fit certificates under canonical inputs.

## Implementation notes

* All input encodings, output decoders, and instruction-bound formulas are marked `@[expose]` so
  concrete test witnesses and downstream clients can reduce them directly without `import all`.
* `decodeVec_set` is registered as `@[simp]` so register updates (`y.set r v`) simplify away when
  decoding vectors from machine memory.
-/

public section

namespace Cslib.Algorithms.WordRAM.SparseLinearAlgebra

open Cslib.WordRAM Matrix Polynomial

/-! ## Closed-form instruction bounds -/

/-- Closed-form upper instruction bound (`O(n + m)`) for one CSR sparse matrix-vector product
modulo `p`. -/
@[expose]
def spmvTime (n m : ℕ) : ℕ := 19 * m + 14 * n + 12

/-- Closed-form upper instruction bound (`O((n + 1)(n + m) + (n + 1) log p)`) for the
deterministic single-projection Krylov step (including header decoding
and output-list packing). -/
@[expose]
def projectedKrylovStepTime (n m p : ℕ) : ℕ :=
  (3 * n + 2) * spmvTime n m + 92 * n ^ 2 + (n + 1) * (18 * Nat.log 2 p + 29) + 120

/-- Closed-form upper instruction bound (`O((d + 1) n (n + m) + (d + 1) log p)`, worst-case
`O((n + 1) n (n + m) + (n + 1) log p)` at `d = n`) for unconditional deterministic
coordinate-adaptive Krylov solving at minimal polynomial degree `d` (including header decoding and
output-list packing). -/
@[expose]
def adaptiveKrylovTime (n m d p : ℕ) : ℕ :=
  (3 * d + 2) * n * spmvTime n m + 64 * n * max 1 d + 24 * n ^ 2 +
    (d + 1) * (18 * Nat.log 2 p + 29) + 96 * n + 380

/-! ## Public output registers -/

/-- Output status register (`1` = certified solution `A *ᵥ x = b`, `2` = certified nonzero kernel
vector `z ≠ 0 ∧ A *ᵥ z = 0`, `0` = inconclusive projection). -/
abbrev rStatus : Fin 32 := 0

/-- Output degree register holding `(minpolyVec S.toMatrix S.toRhs).natDegree` after
`adaptiveKrylovCode`. -/
abbrev rDeg : Fin 32 := 1

/-- Output-list base address register returned by `projectedKrylovStepProgram` and
`adaptiveKrylovProgram` under the `Cslib.WordRAM.ExecutesList` convention. -/
abbrev rOut : Fin 32 := 3

/-! ## Input encodings and word-width fit certificates -/

private def csrPrefix (S : SparseModPSystem) : List ℕ :=
  S.dim :: S.modulus ::
    ((List.range (S.dim + 1)).map (CSR.offset S.dim S.rows) ++
      (List.finRange S.dim).flatMap fun u =>
        (S.rows u).flatMap fun e => [(e.fst : ℕ), e.snd])

/-- Contiguous CSR + RHS word-list encoding of `S` for `State.init` / `Data.init`:
`[n, p, offset 0, …, offset n, col_0, val_0, …, col_{m-1}, val_{m-1}, rhs_0, …, rhs_{n-1}]`. -/
@[expose]
def encodeAdaptiveInput (S : SparseModPSystem) : List ℕ :=
  S.dim :: S.modulus ::
    ((List.range (S.dim + 1)).map (CSR.offset S.dim S.rows) ++
      ((List.finRange S.dim).flatMap fun u =>
        (S.rows u).flatMap fun e => [(e.fst : ℕ), e.snd]) ++
      (List.finRange S.dim).map S.rhs)

/-- Contiguous CSR + RHS + projection word-list encoding of `(S, u)` for `State.init` / `Data.init`:
`encodeAdaptiveInput S ++ [u_0, …, u_{n-1}]`. -/
@[expose]
def encodeProjectedKrylovInput (S : SparseModPSystem) (u : Fin S.dim → ℕ) : List ℕ :=
  encodeAdaptiveInput S ++ (List.finRange S.dim).map u

private theorem encodeAdaptiveInput_eq_append (S : SparseModPSystem) :
    encodeAdaptiveInput S = csrPrefix S ++ (List.finRange S.dim).map S.rhs := by
  simp only [encodeAdaptiveInput, csrPrefix, List.cons_append, List.append_assoc]

private theorem length_csrPrefix (S : SparseModPSystem) :
    (csrPrefix S).length = S.dim + 2 * CSR.m S.dim S.rows + 3 := by
  by_cases h : 0 < S.dim
  · have hlen := CSR.encode_length S.dim ⟨0, h⟩ S.rows id
    simpa only [csrPrefix, CSR.encode, id_eq, List.length_cons] using hlen
  · have hdim : S.dim = 0 := by omega
    cases S with
    | mk dim modulus rows rhs =>
      dsimp only at hdim
      subst hdim
      simp [csrPrefix, CSR.m]

/-- `encodeAdaptiveInput S` has length `2 * S.dim + 2 * CSR.m S.dim S.rows + 3`. -/
theorem encodeAdaptiveInput_length (S : SparseModPSystem) :
    (encodeAdaptiveInput S).length = 2 * S.dim + 2 * CSR.m S.dim S.rows + 3 := by
  rw [encodeAdaptiveInput_eq_append, List.length_append, length_csrPrefix, List.length_map,
    List.length_finRange]
  omega

/-- `encodeProjectedKrylovInput S u` has length `3 * S.dim + 2 * CSR.m S.dim S.rows + 3`. -/
theorem encodeProjectedKrylovInput_length (S : SparseModPSystem) (u : Fin S.dim → ℕ) :
    (encodeProjectedKrylovInput S u).length = 3 * S.dim + 2 * CSR.m S.dim S.rows + 3 := by
  rw [encodeProjectedKrylovInput, List.length_append, encodeAdaptiveInput_length, List.length_map,
    List.length_finRange]
  omega

private theorem mem_encodeAdaptiveInput_fits {w : ℕ} (S : SparseModPSystem) (hcan : S.IsCanonical)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24)) :
    ∀ x ∈ encodeAdaptiveInput S, Fits w x := by
  have hfit_p : Fits w S.modulus := hmod.of_le (by omega)
  intro x hx
  rw [encodeAdaptiveInput_eq_append, List.mem_append] at hx
  rcases hx with hx | hx
  · simp only [csrPrefix, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | hx_off | hx_edge
    · exact hspace.of_le (by
        unfold CSR.dbase
        omega)
    · exact hfit_p
    · simp only [List.mem_map, List.mem_range] at hx_off
      rcases hx_off with ⟨i, hi, rfl⟩
      have hle : CSR.offset S.dim S.rows i ≤ CSR.m S.dim S.rows :=
        CSR.offset_n S.dim S.rows ▸ CSR.offset_mono S.dim S.rows (by omega)
      exact hspace.of_le (by
        unfold CSR.dbase
        omega)
    · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
        List.not_mem_nil, or_false] at hx_edge
      rcases hx_edge with ⟨u, ⟨v, c⟩, he, rfl | rfl⟩
      · have := v.isLt
        exact hspace.of_le (by
          unfold CSR.dbase
          omega)
      · exact hfit_p.of_le (le_of_lt (hcan.rows_lt u (v, x) he))
  · simp only [List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    exact hfit_p.of_le (le_of_lt (hcan.rhs_lt i))

/-- `encodeAdaptiveInput S` fits in word width `w` whenever `S.IsCanonical` and the standard
modulus and scratch-space word-width bounds hold. -/
theorem inputFits_encodeAdaptiveInput {w : ℕ} (S : SparseModPSystem) (hcan : S.IsCanonical)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 32)) :
    InputFits w (encodeAdaptiveInput S) :=
  ⟨by
      rw [encodeAdaptiveInput_length]
      exact hspace.of_le (by
        unfold CSR.dbase
        omega),
   mem_encodeAdaptiveInput_fits S hcan hmod (hspace.of_le (by omega))⟩

/-- `encodeProjectedKrylovInput S u` fits in word width `w` whenever `S.IsCanonical`, `u` has
canonical entries `< S.modulus`, and the standard modulus and scratch-space word-width bounds
hold. -/
theorem inputFits_encodeProjectedKrylovInput {w : ℕ} (S : SparseModPSystem) (u : Fin S.dim → ℕ)
    (hcan : S.IsCanonical) (hu_lt : ∀ i : Fin S.dim, u i < S.modulus)
    (hmod : Fits w (S.modulus * S.modulus + S.modulus + 4))
    (hspace : Fits w (CSR.dbase S.dim S.rows + 10 * S.dim + 24)) :
    InputFits w (encodeProjectedKrylovInput S u) := by
  refine ⟨by
      rw [encodeProjectedKrylovInput_length]
      exact hspace.of_le (by
        unfold CSR.dbase
        omega), fun x hx => ?_⟩
  rw [encodeProjectedKrylovInput, List.mem_append] at hx
  rcases hx with hx | hx
  · exact mem_encodeAdaptiveInput_fits S hcan hmod hspace x hx
  · simp only [List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    exact hmod.of_le (by
      have := hu_lt i
      omega)

/-! ## Output word-list and in-memory decoders -/

/-- Decodes the status word (`1` = verified solution, `2` = verified nonzero kernel witness,
`0` = separating failure) from a `projectedKrylovStepProgram` output list
`[status, x_0, …, x_{n-1}]`. -/
@[expose]
def decodeProjectedKrylovStatus (ws : List ℕ) : ℕ :=
  ws.getD 0 0

/-- Decodes the candidate solution or kernel vector `Fin S.dim → ZMod S.modulus` from a
`projectedKrylovStepProgram` output list `[status, x_0, …, x_{n-1}]`. -/
@[expose]
def decodeProjectedKrylovVec (S : SparseModPSystem) (ws : List ℕ) : Fin S.dim → ZMod S.modulus :=
  fun i => (ws.getD (i.val + 1) 0 : ZMod S.modulus)

/-- Decodes the status word (`1` = solved, `2` = nonzero kernel witness) from an
`adaptiveKrylovProgram` output list `[status, deg, x_0, …, x_{n-1}, c_0, …, c_deg]`. -/
@[expose]
def decodeAdaptiveStatus (ws : List ℕ) : ℕ :=
  ws.getD 0 0

/-- Decodes the minimal-polynomial degree `deg` from an `adaptiveKrylovProgram` output list
`[status, deg, x_0, …, x_{n-1}, c_0, …, c_deg]`. -/
@[expose]
def decodeAdaptiveDeg (ws : List ℕ) : ℕ :=
  ws.getD 1 0

/-- Decodes the solution or kernel vector `Fin S.dim → ZMod S.modulus` from an
`adaptiveKrylovProgram` output list `[status, deg, x_0, …, x_{n-1}, c_0, …, c_deg]`. -/
@[expose]
def decodeAdaptiveVec (S : SparseModPSystem) (ws : List ℕ) : Fin S.dim → ZMod S.modulus :=
  fun i => (ws.getD (i.val + 2) 0 : ZMod S.modulus)

/-- Decodes the minimal polynomial `Polynomial (ZMod S.modulus)` from an `adaptiveKrylovProgram`
output list `[status, deg, x_0, …, x_{n-1}, c_0, …, c_deg]`. -/
@[expose]
noncomputable def decodeAdaptivePoly (S : SparseModPSystem) (ws : List ℕ) :
    Polynomial (ZMod S.modulus) :=
  ∑ k ∈ Finset.range (decodeAdaptiveDeg ws + 1),
    Polynomial.monomial k (ws.getD (S.dim + k + 2) 0 : ZMod S.modulus)

/-- Decoded output vector `Fin S.dim → ZMod S.modulus` from `[dbase + 2 * n, dbase + 3 * n)`. -/
@[expose]
def decodeVec (S : SparseModPSystem) (y : Data 32) : Fin S.dim → ZMod S.modulus :=
  fun i => (y.mem (CSR.dbase S.dim S.rows + 2 * S.dim + i.val) : ZMod S.modulus)

/-- Updating a register does not change `decodeVec S y`. -/
@[simp]
theorem decodeVec_set (S : SparseModPSystem) (y : Data 32) (r : Fin 32) (v : ℕ) :
    decodeVec S (y.set r v) = decodeVec S y := rfl

/-- Decoded output polynomial `Polynomial (ZMod S.modulus)` from `[dbase + 6 * n, …]` with degree
`y.regs rDeg`. -/
@[expose]
noncomputable def decodePoly (S : SparseModPSystem) (y : Data 32) : Polynomial (ZMod S.modulus) :=
  ∑ k ∈ Finset.range (y.regs rDeg + 1),
    Polynomial.monomial k (y.mem (CSR.dbase S.dim S.rows + 6 * S.dim + k) : ZMod S.modulus)

end Cslib.Algorithms.WordRAM.SparseLinearAlgebra
