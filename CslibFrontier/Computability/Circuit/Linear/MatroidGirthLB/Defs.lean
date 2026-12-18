/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Tactic.NormNum

/-!
# Systematic Matroid Invariants and Linear Circuit Models

Core definitions for the two-sided theory relating static systematic matroid invariants—primal
girth `g(M_M)`, dual girth / cogirth `g*(M_M)`, and branch-width `bw(M_M)`—to bounded-depth
non-synchronous linear circuits (depths 2 and 3 over arbitrary fields `F`) and depth-tracked
fan-in-2 XOR circuits over `ZMod 2`.

## Main definitions

* `Cslib.Circuits.Linear.MatroidGirthLB.hammingWeight`, `matrixNNZ`: classical Hamming weight
  (agreeing with Mathlib's `hammingNorm`) and matrix sparsity `‖M‖₀`.
* `Cslib.Circuits.Linear.MatroidGirthLB.systematicMatrix`, `primalCode`, `dualCode`,
  `supportedOn`, `matroidGirth`, `matroidCogirth`, `matroidColRank`, `matroidConnectivity`,
  `BranchTree`, `matroidBranchWidth`: systematic parity-check matroid `M([-I_m | M])` and its
  primal/dual codes, girth, cogirth, cut-rank connectivity, and branch-width.
* `Cslib.Circuits.Linear.MatroidGirthLB.LinearDAG`, `Depth2Circuit`, `depth2WireComplexity`,
  `Depth3Circuit`, `depth3WireComplexity`: weighted linear DAGs and non-synchronous depth-2 /
  depth-3 linear circuits over an arbitrary field `F`.
* `Cslib.Circuits.Linear.MatroidGirthLB.XORGate`, `XORCircuit`: fan-in-2 XOR circuits over
  `ZMod 2` tracking both gate count and circuit depth.
* `Cslib.Circuits.Linear.MatroidGirthLB.gvRateHalf`, `depth2LowerBound`, `depth3LowerBound`,
  `extendedHamming84`: rate-`1/2` Gilbert–Varshamov threshold `H₂⁻¹(1/2)` (using Mathlib's
  `Real.binEntropy`), closed-form depth-2 and depth-3 lower-bound functions, and the Extended
  Hamming `[8, 4, 4]` systematic matrix `J₄ - I₄`.

## Main results

* `ℕ∞` girth characterizations (`matroidGirth_eq_top_iff`, `matroidGirth_mem_of_pos`,
  `matroidGirth_le`, `le_matroidGirth_iff`, `matroidGirth_le_add_one`), basic weight helpers
  (`hammingWeight_le_card`, `hammingWeight_single`), and attainment / non-vacuity lemmas for the
  `sInf`/`sSup` invariants (`depth2WireComplexity_exists`, `depth3WireComplexity_exists`,
  `matroidBranchWidth_exists`, `gvRateHalf_mem_Icc`).

## References

* [A. Gál, K. A. Hansen, M. Koucký, P. Pudlák, E. Viola, *Tight Bounds on Computing
  Error-Correcting Codes by Bounded-Depth Circuits with Arbitrary Gates*]
  [GalHansenKouckyPudlakViola2013]
* [P. Pudlák, *Communication in bounded depth circuits*][Pudlak1994]
* [S. Jukna, *Boolean Function Complexity*][Jukna2012]
-/

public section

open scoped BigOperators

namespace Cslib.Circuits.Linear.MatroidGirthLB

/-! ## Hamming Weight, Sparsity, and Systematic Matroid Invariants -/

/-- Hamming weight `wt(v)` of a vector `v : Fin n → F` (without requiring `[DecidableEq F]`). -/
@[expose] noncomputable def hammingWeight {n : ℕ} {F : Type*} [Zero F] (v : Fin n → F) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter (fun i => v i ≠ 0)).card

/-- `hammingWeight` agrees with Mathlib's `hammingNorm` whenever `[DecidableEq F]` is available. -/
@[simp] theorem hammingWeight_eq_hammingNorm {n : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (v : Fin n → F) : hammingWeight v = hammingNorm v := by
  classical
  simp only [hammingWeight, hammingNorm]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Decidable filter-cardinality formula for `hammingWeight` when `[DecidableEq F]` is available. -/
theorem hammingWeight_eq_card_filter {n : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (v : Fin n → F) :
    hammingWeight v = (Finset.univ.filter (fun i : Fin n => v i ≠ 0)).card := by
  rw [hammingWeight_eq_hammingNorm, hammingNorm]

/-- The Hamming weight of a vector in `Fin n → F` is at most `n`. -/
theorem hammingWeight_le_card {n : ℕ} {F : Type*} [Zero F] (v : Fin n → F) :
    hammingWeight v ≤ n := by
  classical
  unfold hammingWeight
  simpa using (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => v i ≠ 0))

/-- A standard basis vector `Pi.single j 1` has Hamming weight `1`. -/
theorem hammingWeight_single {n : ℕ} {F : Type*} [Zero F] [One F] [NeZero (1 : F)] (j : Fin n) :
    hammingWeight (Pi.single j (1 : F)) = 1 := by
  classical
  unfold hammingWeight
  have h :
      Finset.univ.filter (fun i : Fin n => (Pi.single j (1 : F) : Fin n → F) i ≠ 0) = {j} := by
    ext i
    simp [Pi.single_apply, NeZero.ne]
  rw [h, Finset.card_singleton]

/-- Number of nonzero entries `‖M‖₀` of a matrix `M : Matrix (Fin m) (Fin n) F`. -/
@[expose] noncomputable def matrixNNZ {m n : ℕ} {F : Type*} [Zero F]
    (M : Matrix (Fin m) (Fin n) F) : ℕ :=
  open scoped Classical in
  (Finset.univ.filter (fun p : Fin m × Fin n => M p.1 p.2 ≠ 0)).card

/-- Decidable filter-cardinality formula for `matrixNNZ` when `[DecidableEq F]` is available. -/
theorem matrixNNZ_eq_card_filter {m n : ℕ} {F : Type*} [Zero F] [DecidableEq F]
    (M : Matrix (Fin m) (Fin n) F) :
    matrixNNZ M = (Finset.univ.filter (fun p : Fin m × Fin n => M p.1 p.2 ≠ 0)).card := by
  unfold matrixNNZ
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Systematic parity-check matrix `H_M = [-I_m | M]` on ground set `Fin m ⊕ Fin n`. -/
@[expose] def systematicMatrix {m n : ℕ} {F : Type*} [Ring F]
    (M : Matrix (Fin m) (Fin n) F) : Matrix (Fin m) (Fin m ⊕ Fin n) F :=
  Matrix.fromCols (-(1 : Matrix (Fin m) (Fin m) F)) M

/-- Primal systematic linear code `C_M = {(M x, x) : x ∈ F^n} ⊆ F^{m + n}`. -/
@[expose] def primalCode {m n : ℕ} {F : Type*} [Field F] (M : Matrix (Fin m) (Fin n) F) :
    Submodule F (Fin m ⊕ Fin n → F) :=
  LinearMap.range
    ({ toFun := fun x => Sum.elim (M.mulVec x) x
       map_add' := fun x y => by ext i; cases i <;> simp [Matrix.mulVec_add]
       map_smul' := fun c x => by ext i; cases i <;> simp [Matrix.mulVec_smul] } :
      (Fin n → F) →ₗ[F] (Fin m ⊕ Fin n → F))

/-- Dual systematic linear code `C_M^⊥ = {(-c, Mᵀ c) : c ∈ F^m} ⊆ F^{m + n}`. -/
@[expose] def dualCode {m n : ℕ} {F : Type*} [Field F] (M : Matrix (Fin m) (Fin n) F) :
    Submodule F (Fin m ⊕ Fin n → F) :=
  LinearMap.range
    ({ toFun := fun c => Sum.elim (-c) (M.transpose.mulVec c)
       map_add' := fun x y => by ext i; cases i <;> simp [Matrix.mulVec_add, add_comm]
       map_smul' := fun c x => by ext i; cases i <;> simp [Matrix.mulVec_smul] } :
      (Fin m → F) →ₗ[F] (Fin m ⊕ Fin n → F))

/-- Subspace of vectors supported inside `A : Finset α`. -/
@[expose] def supportedOn {α : Type*} {F : Type*} [Field F] (A : Finset α) :
    Submodule F (α → F) where
  carrier := { v | ∀ i, i ∉ A → v i = 0 }
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := rfl
  smul_mem' c _ ha i hi := by simp [ha i hi]

/-- Primal girth `g(M_M) = min_{x ≠ 0} (wt(x) + wt(M x))` of the systematic matroid `M_M`,
valued in `ℕ∞` (`⊤` when `n = 0`, where no nonzero vector `x : Fin n → F` exists). -/
@[expose] noncomputable def matroidGirth {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) : ℕ∞ :=
  ⨅ x : { x : Fin n → F // x ≠ 0 },
    ((hammingWeight x.val + hammingWeight (M.mulVec x.val) : ℕ) : ℕ∞)

/-- Dual girth (cogirth) `g*(M_M) = g(M_{Mᵀ}) = min_{c ≠ 0} (wt(c) + wt(Mᵀ c))`, valued in `ℕ∞`
(`⊤` when `m = 0`). -/
@[expose] noncomputable def matroidCogirth {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) : ℕ∞ :=
  matroidGirth M.transpose

/-- `matroidGirth M = ⊤` iff `n = 0` (when no nonzero vector `x : Fin n → F` exists). -/
@[simp] theorem matroidGirth_eq_top_iff {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) :
    matroidGirth M = ⊤ ↔ n = 0 := by
  rw [← not_iff_not, ← ne_eq, matroidGirth, ENat.iInf_subtype_natCast_ne_top_iff
    (d := fun x => hammingWeight x + hammingWeight (M.mulVec x))]
  constructor
  · rintro ⟨x, hx⟩ rfl
    exact hx (Subsingleton.elim x 0)
  · intro hn
    refine ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1, fun h => ?_⟩
    have h0 := congr_fun h ⟨0, Nat.pos_of_ne_zero hn⟩
    simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at h0

/-- Attainment of `matroidGirth` whenever `1 ≤ n`. -/
theorem matroidGirth_mem_of_pos {m n : ℕ} {F : Type*} [Field F] (hn : 1 ≤ n)
    (M : Matrix (Fin m) (Fin n) F) :
    ∃ x : Fin n → F, x ≠ 0 ∧
      ((hammingWeight x + hammingWeight (M.mulVec x) : ℕ) : ℕ∞) = matroidGirth M := by
  have hfin : matroidGirth M ≠ ⊤ := mt (matroidGirth_eq_top_iff M).mp (by omega)
  exact ENat.exists_eq_iInf_subtype_natCast
    (d := fun x => hammingWeight x + hammingWeight (M.mulVec x))
    ((ENat.iInf_subtype_natCast_ne_top_iff
      (d := fun x => hammingWeight x + hammingWeight (M.mulVec x))).mp hfin)

/-- Every nonzero vector upper-bounds `matroidGirth`. -/
theorem matroidGirth_le {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) {x : Fin n → F} (hx : x ≠ 0) :
    matroidGirth M ≤ ((hammingWeight x + hammingWeight (M.mulVec x) : ℕ) : ℕ∞) :=
  ENat.iInf_subtype_natCast_le
    (d := fun x => hammingWeight x + hammingWeight (M.mulVec x)) hx

/-- Lower bounds on `matroidGirth M` are lower bounds on `wt(x) + wt(M x)` for all `x ≠ 0`. -/
theorem le_matroidGirth_iff {m n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin m) (Fin n) F} {k : ℕ∞} :
    k ≤ matroidGirth M ↔
      ∀ x : Fin n → F, x ≠ 0 →
        k ≤ ((hammingWeight x + hammingWeight (M.mulVec x) : ℕ) : ℕ∞) :=
  ENat.le_iInf_subtype_natCast_iff
    (d := fun x => hammingWeight x + hammingWeight (M.mulVec x))

/-- Whenever `1 ≤ n`, the primal girth of `M ∈ F^{m × n}` is at most `m + 1`. -/
theorem matroidGirth_le_add_one {m n : ℕ} {F : Type*} [Field F]
    (hn : 1 ≤ n) (M : Matrix (Fin m) (Fin n) F) :
    matroidGirth M ≤ ((m + 1 : ℕ) : ℕ∞) := by
  let j0 : Fin n := ⟨0, hn⟩
  let x : Fin n → F := Pi.single j0 (1 : F)
  have hx : x ≠ 0 := fun h => by
    have h0 := congr_fun h j0
    simp only [x, Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at h0
  have h1 := matroidGirth_le M hx
  have h2 : hammingWeight x = 1 := hammingWeight_single j0
  have h3 : hammingWeight (M.mulVec x) ≤ m := hammingWeight_le_card (M.mulVec x)
  exact h1.trans (Nat.cast_le.mpr (by omega))

/-- Column-matroid rank `r(A)` of a subset `A ⊆ Fin m ⊕ Fin n` in `H_M = [-I_m | M]`. -/
@[expose] noncomputable def matroidColRank {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) (A : Finset (Fin m ⊕ Fin n)) : ℕ :=
  Module.finrank F
    (Submodule.span F ((fun j => (systematicMatrix M).col j) '' (A : Set (Fin m ⊕ Fin n))))

/-- Matroid connectivity function `λ_{M_M}(A) = r(A) + r(E \ A) - r(E)`. -/
@[expose] noncomputable def matroidConnectivity {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) (A : Finset (Fin m ⊕ Fin n)) : ℕ :=
  matroidColRank M A + matroidColRank M Aᶜ - matroidColRank M Finset.univ

/-- Rooted full binary tree over ground set `α`, representing a subcubic branch-decomposition
(via subdividing an arbitrary edge of an unrooted cubic tree with `|α| ≥ 2` leaves, which preserves
the exact family of unordered edge bipartitions). -/
inductive BranchTree (α : Type*) where
  | leaf : α → BranchTree α
  | node : BranchTree α → BranchTree α → BranchTree α

/-- List of leaves of a `BranchTree`. -/
@[expose] def BranchTree.leavesList {α : Type*} : BranchTree α → List α
  | .leaf a => [a]
  | .node l r => l.leavesList ++ r.leavesList

/-- Finset of leaves of a `BranchTree`. -/
@[expose] def BranchTree.leaves {α : Type*} [DecidableEq α] (t : BranchTree α) : Finset α :=
  t.leavesList.toFinset

/-- A `BranchTree α` is a valid branch-decomposition of `α` iff its leaves list every element of
`α` exactly once. -/
@[expose] def BranchTree.IsValid {α : Type*} [Fintype α] [DecidableEq α]
    (t : BranchTree α) : Prop :=
  t.leavesList.Nodup ∧ t.leavesList.toFinset = Finset.univ

/-- Width `max_{S subtree} (conn(leaves(S)) + 1)` of a branch-decomposition tree.
Because `conn(Finset.univ) = 0 ≤ conn(A)` for all `A`, including the root leaves the maximum
unchanged and equals `max_{e ∈ E(T)} (conn(A_e) + 1)` on the corresponding unrooted cubic tree. -/
@[expose] def BranchTree.width {α : Type*} [DecidableEq α] (conn : Finset α → ℕ) :
    BranchTree α → ℕ
  | .leaf a => conn {a} + 1
  | .node l r => max (conn (BranchTree.node l r).leaves + 1)
      (max (l.width conn) (r.width conn))

/-- Matroid branch-width `bw(M_M)` of the systematic matroid `M_M` (with convention `0` when
`|E| = m + n ≤ 1`). -/
@[expose] noncomputable def matroidBranchWidth {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) : ℕ :=
  if m + n ≤ 1 then 0
  else sInf { w : ℕ | ∃ t : BranchTree (Fin m ⊕ Fin n),
    t.IsValid ∧ t.width (matroidConnectivity M) = w }

private def branchTreeOfList {α : Type*} : (l : List α) → l ≠ [] → BranchTree α
  | [a], _ => .leaf a
  | a :: b :: rest, _ => .node (.leaf a) (branchTreeOfList (b :: rest) (List.cons_ne_nil _ _))

private theorem branchTreeOfList_leavesList {α : Type*} (l : List α) (hl : l ≠ []) :
    (branchTreeOfList l hl).leavesList = l := by
  match l, hl with
  | [a], _ => rfl
  | a :: b :: rest, _ =>
    simp only [branchTreeOfList, BranchTree.leavesList, List.cons_append, List.nil_append]
    rw [branchTreeOfList_leavesList (b :: rest) (List.cons_ne_nil _ _)]

/-- Every nonempty finite type admits a valid `BranchTree`. -/
theorem exists_valid_branchTree {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    ∃ t : BranchTree α, t.IsValid := by
  let l : List α := (Finset.univ : Finset α).toList
  have hl : l ≠ [] := by
    intro h
    have h0 : l.length = 0 := by
      rw [h]
      rfl
    rw [Finset.length_toList, Finset.card_univ] at h0
    exact Fintype.card_ne_zero h0
  refine ⟨branchTreeOfList l hl, ?_, ?_⟩
  · rw [branchTreeOfList_leavesList]
    exact Finset.nodup_toList _
  · rw [branchTreeOfList_leavesList]
    ext a
    simp only [List.mem_toFinset, Finset.mem_toList, Finset.mem_univ, l]

/-- Attainment of `matroidBranchWidth` whenever `2 ≤ m + n`. -/
theorem matroidBranchWidth_exists {m n : ℕ} {F : Type*} [Field F] (h : 2 ≤ m + n)
    (M : Matrix (Fin m) (Fin n) F) :
    ∃ t : BranchTree (Fin m ⊕ Fin n),
      t.IsValid ∧ t.width (matroidConnectivity M) = matroidBranchWidth M := by
  have : Nonempty (Fin m ⊕ Fin n) := by
    by_cases hm : 0 < m
    · exact ⟨Sum.inl ⟨0, hm⟩⟩
    · exact ⟨Sum.inr ⟨0, by omega⟩⟩
  obtain ⟨t₀, ht₀⟩ := exists_valid_branchTree (α := Fin m ⊕ Fin n)
  have hnot : ¬ m + n ≤ 1 := by omega
  simp only [matroidBranchWidth, hnot, ↓reduceIte]
  have hne : { w : ℕ | ∃ t : BranchTree (Fin m ⊕ Fin n),
      t.IsValid ∧ t.width (matroidConnectivity M) = w }.Nonempty :=
    ⟨t₀.width (matroidConnectivity M), t₀, ht₀, rfl⟩
  exact Nat.sInf_mem hne

/-! ## General Weighted Linear DAGs and Bounded-Depth Non-Synchronous Linear Circuits -/

/-- A general topologically ordered weighted linear DAG over `F` with `n` inputs `X = Fin n`,
`numInternal` internal nodes `Z = Fin numInternal`, and `m` outputs `Y = Fin m`. Internal edges
`intToInt u v` are strictly forward (`v < u`). -/
structure LinearDAG (F : Type*) [Semiring F] (m n : ℕ) where
  /-- Number of internal nodes `|Z|`. -/
  numInternal : ℕ
  /-- Edge-weight matrix from inputs `Fin n` to internal nodes `Fin numInternal`. -/
  inToInt : Matrix (Fin numInternal) (Fin n) F
  /-- Strictly lower-triangular internal-to-internal edge-weight matrix. -/
  intToInt : Matrix (Fin numInternal) (Fin numInternal) F
  /-- Topological order condition: no backward or self edges among internal nodes. -/
  intToInt_strict : ∀ u v : Fin numInternal, u.val ≤ v.val → intToInt u v = 0
  /-- Edge-weight matrix from internal nodes `Fin numInternal` to outputs `Fin m`. -/
  intToOut : Matrix (Fin m) (Fin numInternal) F
  /-- Direct input-to-output skip-edge weight matrix. -/
  inToOut : Matrix (Fin m) (Fin n) F

/-- Linear form computed at internal node `u : Fin G.numInternal`. -/
@[expose] def LinearDAG.internalForm {F : Type*} [Semiring F] {m n : ℕ} (G : LinearDAG F m n)
    (u : Fin G.numInternal) : Fin n → F :=
  fun j =>
    G.inToInt u j +
      ∑ v : Fin G.numInternal,
        if _ : v.val < u.val then G.intToInt u v * G.internalForm v j else 0
termination_by u.val

/-- Matrix computed by a `LinearDAG`. -/
@[expose] def LinearDAG.matrix {F : Type*} [Semiring F] {m n : ℕ} (G : LinearDAG F m n) :
    Matrix (Fin m) (Fin n) F :=
  Matrix.of fun i j =>
    G.inToOut i j + ∑ u : Fin G.numInternal, G.intToOut i u * G.internalForm u j

/-- Reachability of internal node `u` from input subset `X₀` in `G - C`. -/
@[expose] def LinearDAG.intReachable {F : Type*} [Semiring F] {m n : ℕ} (G : LinearDAG F m n)
    (X₀ : Finset (Fin n)) (C : Finset (Fin G.numInternal)) (u : Fin G.numInternal) : Prop :=
  u ∉ C ∧
    ((∃ j ∈ X₀, G.inToInt u j ≠ 0) ∨
      ∃ (v : Fin G.numInternal) (_ : v.val < u.val), G.intToInt u v ≠ 0 ∧ G.intReachable X₀ C v)
termination_by u.val

/-- Output set `Y₀(X₀, C) ⊆ Fin m` reachable from `X₀` in `G - C`. -/
@[expose] noncomputable def LinearDAG.outReachable {F : Type*} [Semiring F] {m n : ℕ}
    (G : LinearDAG F m n) (X₀ : Finset (Fin n)) (C : Finset (Fin G.numInternal)) :
    Finset (Fin m) :=
  open scoped Classical in
  Finset.univ.filter fun i =>
    (∃ j ∈ X₀, G.inToOut i j ≠ 0) ∨
      ∃ u : Fin G.numInternal, G.intToOut i u ≠ 0 ∧ G.intReachable X₀ C u

/-- A non-synchronous depth-2 linear circuit over `F` computing `A * B + S`. -/
structure Depth2Circuit (F : Type*) [Semiring F] (m n : ℕ) where
  /-- Number of middle-layer internal nodes. -/
  width : ℕ
  /-- Middle-to-output weight matrix. -/
  A : Matrix (Fin m) (Fin width) F
  /-- Input-to-middle weight matrix. -/
  B : Matrix (Fin width) (Fin n) F
  /-- Direct input-to-output bypass weight matrix. -/
  S : Matrix (Fin m) (Fin n) F

/-- Linear map `A * B + S` computed by a `Depth2Circuit`. -/
@[expose] def Depth2Circuit.matrix {F : Type*} [Semiring F] {m n : ℕ}
    (C : Depth2Circuit F m n) : Matrix (Fin m) (Fin n) F :=
  C.A * C.B + C.S

/-- Total wire count `‖A‖₀ + ‖B‖₀ + ‖S‖₀` of a `Depth2Circuit`. -/
@[expose] noncomputable def Depth2Circuit.wireCount {F : Type*} [Semiring F] {m n : ℕ}
    (C : Depth2Circuit F m n) : ℕ :=
  matrixNNZ C.A + matrixNNZ C.B + matrixNNZ C.S

/-- A depth-2 circuit is synchronous when it has no direct input-to-output bypass edges
(`S = 0`). -/
@[expose] def Depth2Circuit.IsSynchronous {F : Type*} [Semiring F] {m n : ℕ}
    (C : Depth2Circuit F m n) : Prop :=
  C.S = 0

/-- Minimum non-synchronous depth-2 wire count `W_2^F(M)`. -/
@[expose] noncomputable def depth2WireComplexity {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) : ℕ :=
  sInf { w : ℕ | ∃ C : Depth2Circuit F m n, C.matrix = M ∧ C.wireCount = w }

/-- Every matrix `M` attains its minimum depth-2 wire complexity via some `Depth2Circuit`. -/
theorem depth2WireComplexity_exists {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) :
    ∃ C : Depth2Circuit F m n, C.matrix = M ∧ C.wireCount = depth2WireComplexity M := by
  let C₀ : Depth2Circuit F m n := ⟨0, 0, 0, M⟩
  have hC₀ : C₀.matrix = M := by
    simp only [Depth2Circuit.matrix, C₀, Matrix.zero_mul, zero_add]
  have hne : { w : ℕ | ∃ C : Depth2Circuit F m n, C.matrix = M ∧ C.wireCount = w }.Nonempty :=
    ⟨C₀.wireCount, C₀, hC₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Any depth-2 circuit computing `M` upper-bounds `depth2WireComplexity M`. -/
theorem depth2WireComplexity_le {m n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin m) (Fin n) F} (C : Depth2Circuit F m n) (hC : C.matrix = M) :
    depth2WireComplexity M ≤ C.wireCount :=
  Nat.sInf_le ⟨C, hC, rfl⟩

/-- A non-synchronous depth-3 linear circuit over `F` with layers `X < Z₁ < Z₂ < Y` and all six
strictly forward edge layers: `B : X → Z₁`, `C : Z₁ → Z₂`, `A : Z₂ → Y`, `P : X → Z₂`,
`Q : Z₁ → Y`, and `S : X → Y`. -/
structure Depth3Circuit (F : Type*) [Semiring F] (m n : ℕ) where
  /-- Size of first internal layer `Z₁`. -/
  width1 : ℕ
  /-- Size of second internal layer `Z₂`. -/
  width2 : ℕ
  /-- Edge-weight matrix `Z₂ → Y`. -/
  A : Matrix (Fin m) (Fin width2) F
  /-- Edge-weight matrix `Z₁ → Z₂`. -/
  C : Matrix (Fin width2) (Fin width1) F
  /-- Edge-weight matrix `X → Z₁`. -/
  B : Matrix (Fin width1) (Fin n) F
  /-- Skip edge-weight matrix `X → Z₂`. -/
  P : Matrix (Fin width2) (Fin n) F
  /-- Skip edge-weight matrix `Z₁ → Y`. -/
  Q : Matrix (Fin m) (Fin width1) F
  /-- Direct skip edge-weight matrix `X → Y`. -/
  S : Matrix (Fin m) (Fin n) F

/-- Linear map `A * C * B + A * P + Q * B + S` computed by a `Depth3Circuit`. -/
@[expose] def Depth3Circuit.matrix {F : Type*} [Semiring F] {m n : ℕ}
    (G : Depth3Circuit F m n) : Matrix (Fin m) (Fin n) F :=
  G.A * G.C * G.B + G.A * G.P + G.Q * G.B + G.S

/-- Total wire count `‖A‖₀ + ‖C‖₀ + ‖B‖₀ + ‖P‖₀ + ‖Q‖₀ + ‖S‖₀` of a `Depth3Circuit`. -/
@[expose] noncomputable def Depth3Circuit.wireCount {F : Type*} [Semiring F] {m n : ℕ}
    (G : Depth3Circuit F m n) : ℕ :=
  matrixNNZ G.A + matrixNNZ G.C + matrixNNZ G.B + matrixNNZ G.P + matrixNNZ G.Q + matrixNNZ G.S

/-- A depth-3 circuit is synchronous when only adjacent-layer edges are present
(`P = Q = S = 0`). -/
@[expose] def Depth3Circuit.IsSynchronous {F : Type*} [Semiring F] {m n : ℕ}
    (G : Depth3Circuit F m n) : Prop :=
  G.P = 0 ∧ G.Q = 0 ∧ G.S = 0

/-- Minimum non-synchronous depth-3 wire count `W_3^F(M)`. -/
@[expose] noncomputable def depth3WireComplexity {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) : ℕ :=
  sInf { w : ℕ | ∃ G : Depth3Circuit F m n, G.matrix = M ∧ G.wireCount = w }

/-- Every matrix `M` attains its minimum depth-3 wire complexity via some `Depth3Circuit`. -/
theorem depth3WireComplexity_exists {m n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin n) F) :
    ∃ G : Depth3Circuit F m n, G.matrix = M ∧ G.wireCount = depth3WireComplexity M := by
  let G₀ : Depth3Circuit F m n := ⟨0, 0, 0, 0, 0, 0, 0, M⟩
  have hG₀ : G₀.matrix = M := by
    simp only [Depth3Circuit.matrix, G₀, Matrix.mul_zero, zero_add]
  have hne : { w : ℕ | ∃ G : Depth3Circuit F m n, G.matrix = M ∧ G.wireCount = w }.Nonempty :=
    ⟨G₀.wireCount, G₀, hG₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Any depth-3 circuit computing `M` upper-bounds `depth3WireComplexity M`. -/
theorem depth3WireComplexity_le {m n : ℕ} {F : Type*} [Field F]
    {M : Matrix (Fin m) (Fin n) F} (G : Depth3Circuit F m n) (hG : G.matrix = M) :
    depth3WireComplexity M ≤ G.wireCount :=
  Nat.sInf_le ⟨G, hG, rfl⟩

/-! ## Fan-In-2 Linear (XOR) Circuits Over `ZMod 2` -/

/-- A single fan-in-2 XOR gate at topological index `t` with distinct strictly earlier inputs
`left < right < n + t`. -/
structure XORGate (n t : ℕ) where
  /-- First (strictly smaller) earlier wire index. -/
  left : Fin (n + t)
  /-- Second earlier wire index. -/
  right : Fin (n + t)
  /-- Distinctness ordering `left < right`. -/
  lt_inputs : left.val < right.val

/-- A fan-in-2 XOR circuit on `n` input wires with `size` gates. -/
structure XORCircuit (n : ℕ) where
  /-- Number of fan-in-2 XOR gates. -/
  size : ℕ
  /-- Sequence of topologically ordered fan-in-2 XOR gates. -/
  gates : (t : Fin size) → XORGate n t.val

/-- Linear form computed at wire `w : Fin (n + C.size)`. -/
@[expose] def XORCircuit.wireVec {n : ℕ} (C : XORCircuit n) (w : Fin (n + C.size)) :
    Fin n → ZMod 2 :=
  if h : w.val < n then
    fun j => if j.val = w.val then 1 else 0
  else
    let g := C.gates ⟨w.val - n, by omega⟩
    let _hl : g.left.val < w.val := by have := g.left.isLt; dsimp at this; omega
    let _hr : g.right.val < w.val := by have := g.right.isLt; dsimp at this; omega
    fun j =>
      C.wireVec ⟨g.left.val, by omega⟩ j + C.wireVec ⟨g.right.val, by omega⟩ j
termination_by w.val

/-- Depth of wire `w : Fin (n + C.size)` (inputs have depth `0`; each gate adds `1 + max`). -/
@[expose] def XORCircuit.wireDepth {n : ℕ} (C : XORCircuit n) (w : Fin (n + C.size)) : ℕ :=
  if h : w.val < n then 0
  else
    let g := C.gates ⟨w.val - n, by omega⟩
    let _hl : g.left.val < w.val := by have := g.left.isLt; dsimp at this; omega
    let _hr : g.right.val < w.val := by have := g.right.isLt; dsimp at this; omega
    1 + max (C.wireDepth ⟨g.left.val, by omega⟩) (C.wireDepth ⟨g.right.val, by omega⟩)
termination_by w.val

/-- Overall depth `max_w depth(w)` of a fan-in-2 XOR circuit. -/
@[expose] def XORCircuit.depth {n : ℕ} (C : XORCircuit n) : ℕ :=
  Finset.univ.sup C.wireDepth

/-- A fan-in-2 XOR circuit computes `M : Matrix (Fin m) (Fin n) (ZMod 2)` iff every nonzero row of
`M` is computed at some wire of `C`. -/
@[expose] def XORCircuit.Computes {m n : ℕ} (C : XORCircuit n)
    (M : Matrix (Fin m) (Fin n) (ZMod 2)) : Prop :=
  ∀ i : Fin m, M i = 0 ∨ ∃ w : Fin (n + C.size), C.wireVec w = M i

/-! ## Binary Entropy, Gilbert–Varshamov Threshold, and Explicit Formulas -/

/-- Binary Shannon entropy in bits `H₂(p) = Real.binEntropy p / Real.log 2` on `(0, 1)`, `0`
elsewhere. Matches `Real.binEntropy p / Real.log 2` on `[0, 1]`. -/
@[expose] noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 then
    -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2
  else 0

/-- On `[0, 1]`, `binaryEntropy p` equals Mathlib's `Real.binEntropy p / Real.log 2`. -/
theorem binaryEntropy_eq_binEntropy_div_log_two {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p = Real.binEntropy p / Real.log 2 := by
  by_cases h : 0 < p ∧ p < 1
  · simp only [binaryEntropy, h, and_self, ↓reduceIte,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog]
    ring
  · rcases hp0.eq_or_lt with rfl | hp0'
    · simp only [binaryEntropy, lt_self_iff_false, false_and, ↓reduceIte, Real.binEntropy_zero,
        zero_div]
    · have hp1' : p = 1 := le_antisymm hp1 (not_lt.mp (fun hlt => h ⟨hp0', hlt⟩))
      subst hp1'
      simp only [binaryEntropy, lt_self_iff_false, and_false, ↓reduceIte, Real.binEntropy_one,
        zero_div]

/-- Rate-`1/2` Gilbert–Varshamov parameter `p* = H₂⁻¹(1/2) ≈ 0.11002786`. -/
@[expose] noncomputable def gvRateHalf : ℝ :=
  sSup { p : ℝ | 0 ≤ p ∧ p ≤ 1 / 2 ∧ binaryEntropy p ≤ 1 / 2 }

/-- The feasible set defining `gvRateHalf` is nonempty and bounded above by `1 / 2`, so
`0 ≤ gvRateHalf ≤ 1 / 2`. -/
theorem gvRateHalf_mem_Icc : 0 ≤ gvRateHalf ∧ gvRateHalf ≤ 1 / 2 := by
  have h0 : (0 : ℝ) ∈ { p : ℝ | 0 ≤ p ∧ p ≤ 1 / 2 ∧ binaryEntropy p ≤ 1 / 2 } := by
    refine ⟨le_rfl, by norm_num, ?_⟩
    simp only [binaryEntropy, lt_self_iff_false, false_and, ↓reduceIte]
    norm_num
  have hbdd : BddAbove { p : ℝ | 0 ≤ p ∧ p ≤ 1 / 2 ∧ binaryEntropy p ≤ 1 / 2 } :=
    ⟨1 / 2, fun _ hp => hp.2.1⟩
  exact ⟨le_csSup hbdd h0, csSup_le ⟨0, h0⟩ (fun _ hp => hp.2.1)⟩

/-- Closed-form depth-2 wire lower-bound function:
`(n / 250) * (ln(d̃) / ln((e * n / d̃) * ln(e * d̃)))^2` with `d̃ = min(d, n)`. -/
@[expose] noncomputable def depth2LowerBound (n d : ℕ) : ℝ :=
  let dt : ℝ := ((min d n : ℕ) : ℝ)
  ((n : ℝ) / 250) *
    (Real.log dt / Real.log ((Real.exp 1 * (n : ℝ) / dt) * Real.log (Real.exp 1 * dt))) ^ 2

/-- Closed-form depth-3 wire lower-bound function:
`(11 / 96) * d̃ * ⌊log_2(1 + ln(n / 16) / ln(40960 * n * (ln(e * n))^3 / d̃))⌋`
with `d̃ = min(d, n)`. -/
@[expose] noncomputable def depth3LowerBound (n d : ℕ) : ℝ :=
  let dt : ℝ := ((min d n : ℕ) : ℝ)
  (11 / 96 : ℝ) * dt *
    (Nat.floor
      (Real.log (1 + Real.log ((n : ℝ) / 16) /
        Real.log (40960 * (n : ℝ) * (Real.log (Real.exp 1 * (n : ℝ))) ^ 3 / dt)) /
      Real.log 2) : ℝ)

/-- Systematic parity matrix `J₄ - I₄` of the Extended Hamming `[8, 4, 4]` binary code. -/
@[expose] def extendedHamming84 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j => if i = j then 0 else 1

end Cslib.Circuits.Linear.MatroidGirthLB

end
