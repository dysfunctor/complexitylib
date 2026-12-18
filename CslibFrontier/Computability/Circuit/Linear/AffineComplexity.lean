/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic
public import CslibFrontier.Computability.Circuit.Boolean.Zhegalkin.AdditiveDefs
public import CslibFrontier.Computability.Circuit.InnerSize
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Reindex
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Circuit.MapOp
import CslibFrontier.Computability.Circuit.Parallel
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Circuit.Simulation
import Mathlib.Data.Nat.Find

/-!
# Fan-in-two linear circuit complexity over the affine basis

This module defines the linear gate complexity `Cslib.Circuits.linearComplexity` of a finite
matrix `M : Matrix O I K` directly in terms of `Cslib.Circuits.Circuit` over
`Cslib.Circuits.affineSignature K`: the least `c.multiarySize` of a fan-in-two circuit
`c : Circuit (affineSignature K) n m` computing `x ↦ M *ᵥ x` (under any enumeration of `I` and
`O`). Constants (arity `0`) and unary scalings (arity `1`) are free, while binary linear gates
(arity `2`) cost `1`.

Over any ring `K`, taking homogeneous parts `w(x) - w(0)` removes all affine constants without
changing outputs (`M *ᵥ 0 = 0`), while free arity-`0` and arity-`1` gates encode zero and scaled
wire readouts, so `linearComplexity` coincides with the binary linear gate count of
[OpenAI2026FiniteFourier]. Over `{0, +}` additive circuits (`Cslib.Circuits.Additive.signature`),
every circuit computing `x ↦ M *ᵥ x` has `linearComplexity M ≤ c.innerSize` (and hence `≤ c.size`).

## Main definitions

* `Cslib.Circuits.linearComplexity`: least `multiarySize` of a fan-in-two affine circuit computing
  a finite matrix.

## Main results

* `Cslib.Circuits.linearComplexity_le_iff`: characterization on `Fin`-indexed matrices directly via
  `Circuit (affineSignature K) n m`, `FanInAtMost 2`, `Computes`, and `multiarySize`.
* `Cslib.Circuits.linearComplexity_le_multiarySize`: any fan-in-two affine circuit computing
  `x ↦ M *ᵥ x` upper-bounds `linearComplexity M` by its `multiarySize`.
* `Cslib.Circuits.linearComplexity_le_additive_innerSize`: any `{0, +}` additive circuit computing
  `x ↦ M *ᵥ x` upper-bounds `linearComplexity M` by its `innerSize`.
* `Cslib.Circuits.linearComplexity_reindex`: index permutations preserve `linearComplexity`.
* `Cslib.Circuits.linearComplexity_diagonal_le`: diagonal input/output scaling does not increase
  `linearComplexity`.
* `Cslib.Circuits.linearComplexity_submatrix_le`: row selection and injective column restriction do
  not increase `linearComplexity`.
* `Cslib.Circuits.linearComplexity_mul_le`: matrix multiplication is subadditive.
* `Cslib.Circuits.linearComplexity_blockDiagonal_le`: block-diagonal copies multiply the bound by
  the block count.
* `Cslib.Circuits.linearComplexity_map_le`: applying a semiring homomorphism entrywise does not
  increase `linearComplexity`.

## References

* [OpenAI, *The Logarithmic Exponent of Finite Fourier Transforms*][OpenAI2026FiniteFourier]
-/

public section

namespace Cslib.Circuits

open scoped Matrix

/-! ### Multiary gate count via weighted program cost -/

private def multiaryCost (σ : Signature) (op : σ.Op) : ℕ :=
  if 2 ≤ σ.Arity op then 1 else 0

private theorem multiarySize_eq_cost {σ : Signature} {n m : ℕ} (c : Circuit σ n m) :
    c.multiarySize = c.program.cost (multiaryCost σ) := by
  rw [Circuit.multiarySize, Program.cost_eq_sum, Program.multiaryGates, Finset.card_filter]
  rfl

private theorem multiarySize_comp {σ : Signature} {n m p : ℕ}
    (d : Circuit σ m p) (c : Circuit σ n m) :
    (d.comp c).multiarySize = c.multiarySize + d.multiarySize := by
  simp only [multiarySize_eq_cost, Circuit.cost_program_comp]

private theorem multiarySize_append {σ : Signature} {n m p : ℕ}
    (c : Circuit σ n m) (d : Circuit σ n p) :
    (c.append d).multiarySize = c.multiarySize + d.multiarySize := by
  simp only [multiarySize_eq_cost, Circuit.cost_program_append]

private theorem multiarySize_parallel {σ : Signature} {n m p q : ℕ}
    (c : Circuit σ n m) (d : Circuit σ p q) :
    (c.parallel d).multiarySize = c.multiarySize + d.multiarySize := by
  simp only [multiarySize_eq_cost, Circuit.cost_program_parallel]

private theorem multiarySize_pi {σ : Signature} {n m : ℕ} (cs : Fin m → Circuit σ n 1) :
    (Circuit.pi cs).multiarySize = ∑ j, (cs j).multiarySize := by
  simp only [multiarySize_eq_cost, Circuit.cost_program_pi]

private theorem multiarySize_mapOp {σ τ : Signature} {n m : ℕ}
    (φ : σ.Hom τ) (c : Circuit σ n m) :
    (c.mapOp φ).multiarySize = c.multiarySize := by
  rw [multiarySize_eq_cost, multiarySize_eq_cost]
  change (c.program.mapOp φ).cost (multiaryCost τ) = c.program.cost (multiaryCost σ)
  rw [Program.cost_mapOp]
  refine congrArg c.program.cost (funext fun op => ?_)
  simp only [Function.comp_apply, multiaryCost, ← Signature.Hom.toFun_eq_coe, φ.arity_eq]

private theorem cost_mapInputs {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program σ n g) (w : σ.Op → ℕ) : (p.mapInputs f).cost w = p.cost w := by
  induction p with
  | empty => rfl
  | gate p line ih => simp only [Program.mapInputs_gate, Program.cost_gate, Line.mapInputs_op, ih]

private theorem multiarySize_mapInputs {σ : Signature} {n n' m : ℕ} (f : Fin n → Fin n')
    (c : Circuit σ n m) : (c.mapInputs f).multiarySize = c.multiarySize := by
  rw [multiarySize_eq_cost, multiarySize_eq_cost, Circuit.mapInputs_program, cost_mapInputs]

private theorem fanInAtMost_mapInputs {σ : Signature} {n n' g : ℕ} (f : Fin n → Fin n')
    (p : Program σ n g) (r : ℕ) : (p.mapInputs f).FanInAtMost r ↔ p.FanInAtMost r := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    simp only [Program.mapInputs_gate, Program.FanInAtMost, Line.mapInputs_op, ih]

private theorem circuit_fanInAtMost_mapInputs {σ : Signature} {n n' m : ℕ} (f : Fin n → Fin n')
    (c : Circuit σ n m) (r : ℕ) : (c.mapInputs f).FanInAtMost r ↔ c.FanInAtMost r :=
  fanInAtMost_mapInputs f c.program r

private theorem fanInAtMost_parallel {σ : Signature} {n m p q r : ℕ}
    {c : Circuit σ n m} {d : Circuit σ p q} (hc : c.FanInAtMost r) (hd : d.FanInAtMost r) :
    (c.parallel d).FanInAtMost r :=
  (hc.comp (Circuit.fanInAtMost_wiring _ _)).append (hd.comp (Circuit.fanInAtMost_wiring _ _))

/-! ### Zero-multiary-size scaling/selection layer and finite-matrix realization -/

section Realization

variable {K : Type*} [Semiring K]

/-- A layer of nullary zero gates and unary scalar-multiplication gates: fan-in at most `1`,
hence `multiarySize = 0`. -/
private def scaledOptionWiring {n m : ℕ} (f : Fin m → Option (K × Fin n)) :
    Circuit (affineSignature K) n m :=
  Circuit.pi fun o =>
    match f o with
    | none => Circuit.oneGate ⟨0, Fin.elim0, 0⟩ Fin.elim0
    | some (a, i) => Circuit.oneGate ⟨1, fun _ => a, 0⟩ fun _ => i

private theorem fanInAtMost_one_scaledOptionWiring {n m : ℕ} (f : Fin m → Option (K × Fin n)) :
    (scaledOptionWiring f).FanInAtMost 1 := by
  refine Circuit.fanInAtMost_pi fun o => ?_
  cases f o with
  | none => simp [Circuit.fanInAtMost_oneGate]
  | some p => simp [Circuit.fanInAtMost_oneGate]

private theorem multiarySize_scaledOptionWiring {n m : ℕ} (f : Fin m → Option (K × Fin n)) :
    (scaledOptionWiring f).multiarySize = 0 :=
  Circuit.multiarySize_eq_zero_of_fanInAtMost_one (fanInAtMost_one_scaledOptionWiring f)

private theorem eval_scaledOptionWiring {n m : ℕ} (f : Fin m → Option (K × Fin n))
    (x : Fin n → K) (o : Fin m) :
    (scaledOptionWiring f).eval (affineInterpretation K) x o =
      match f o with
      | none => 0
      | some (a, i) => a * x i := by
  rw [scaledOptionWiring, Circuit.eval_pi]
  dsimp only
  cases h : f o with
  | none => simp [affineInterpretation]
  | some p => simp [affineInterpretation]

private theorem exists_affineCircuit_row : ∀ {n : ℕ} (r : Fin n → K),
    ∃ c : Circuit (affineSignature K) n 1,
      c.FanInAtMost 2 ∧
      c.Computes (affineInterpretation K) (fun x _ => ∑ i, r i * x i) ∧
      c.multiarySize ≤ n
  | 0, r =>
    ⟨scaledOptionWiring (fun _ : Fin 1 => none),
      (fanInAtMost_one_scaledOptionWiring _).mono (by decide),
      fun x => funext fun o => by simp [eval_scaledOptionWiring],
      by rw [multiarySize_scaledOptionWiring]⟩
  | n + 1, r => by
    obtain ⟨c, hfan, hcomp, hmult⟩ := exists_affineCircuit_row (r ∘ Fin.succ)
    let c' : Circuit (affineSignature K) (n + 1) 1 := c.mapInputs Fin.succ
    let head : Circuit (affineSignature K) (n + 1) 1 :=
      Circuit.wiring (affineSignature K) fun _ => (0 : Fin (n + 1))
    let comb : Circuit (affineSignature K) 2 1 :=
      Circuit.oneGate ⟨2, ![r 0, 1], 0⟩ id
    refine ⟨comb.comp (head.append c'), ?_, ?_, ?_⟩
    · refine ((Circuit.fanInAtMost_oneGate ..).mpr le_rfl).comp ?_
      exact (Circuit.fanInAtMost_wiring _ _).append
        ((circuit_fanInAtMost_mapInputs Fin.succ c 2).mpr hfan)
    · intro x
      funext o
      fin_cases o
      simp only [comb, head, c', Circuit.eval_comp, Circuit.eval_oneGate, affineInterpretation,
        id_eq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Circuit.eval_append,
        Circuit.eval_wiring, Circuit.eval_mapInputs, add_zero, one_mul]
      change r 0 * x 0 + c.eval (affineInterpretation K) (x ∘ Fin.succ) 0 = _
      rw [hcomp (x ∘ Fin.succ), Fin.sum_univ_succ]
      rfl
    · rw [multiarySize_comp, multiarySize_append, Circuit.multiarySize_wiring,
        multiarySize_mapInputs, zero_add]
      have hcomb : comb.multiarySize = 1 := by
        rw [multiarySize_eq_cost, Circuit.cost_program_oneGate]
        rfl
      rw [hcomb]
      exact Nat.add_le_add_right hmult 1

private theorem exists_affineCircuit_fin {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    ∃ c : Circuit (affineSignature K) n m,
      c.FanInAtMost 2 ∧
      c.Computes (affineInterpretation K) (fun x => M *ᵥ x) ∧
      c.multiarySize ≤ m * n := by
  choose cs hfan hcomp hmult using fun o : Fin m => exists_affineCircuit_row (M o)
  refine ⟨Circuit.pi cs, Circuit.fanInAtMost_pi hfan, fun x => funext fun o => ?_, ?_⟩
  · rw [Circuit.eval_pi]
    dsimp only
    rw [hcomp o x]
    rfl
  · rw [multiarySize_pi]
    exact (Finset.sum_le_sum fun o _ => hmult o).trans_eq (by simp)

private theorem exists_affineCircuit_reindex {O I : Type*}
    {m n m' n' : ℕ} (eO : O ≃ Fin m) (eI : I ≃ Fin n) (eO' : O ≃ Fin m') (eI' : I ≃ Fin n')
    (M : Matrix O I K) {s : ℕ}
    (h : ∃ c : Circuit (affineSignature K) n m,
      c.FanInAtMost 2 ∧
      c.Computes (affineInterpretation K) (fun x => Matrix.reindex eO eI M *ᵥ x) ∧
      c.multiarySize ≤ s) :
    ∃ c : Circuit (affineSignature K) n' m',
      c.FanInAtMost 2 ∧
      c.Computes (affineInterpretation K) (fun x => Matrix.reindex eO' eI' M *ᵥ x) ∧
      c.multiarySize ≤ s := by
  obtain ⟨c, hfan, hcomp, hmult⟩ := h
  refine ⟨(c.mapInputs (eI.symm.trans eI')).comapOutputs (eO'.symm.trans eO),
    (circuit_fanInAtMost_mapInputs _ c 2).mpr hfan, fun x => funext fun o => ?_, ?_⟩
  · rw [Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_mapInputs,
      hcomp (x ∘ (eI.symm.trans eI'))]
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.trans_apply, Equiv.symm_apply_apply, Function.comp_apply]
    exact Fintype.sum_equiv (eI.symm.trans eI') _ _ fun j => by
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  · change (c.mapInputs _).multiarySize ≤ s
    rwa [multiarySize_mapInputs]

private def RealizableAtMost {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O I K) (s : ℕ) : Prop :=
  ∃ (eO : O ≃ Fin (Fintype.card O)) (eI : I ≃ Fin (Fintype.card I))
    (c : Circuit (affineSignature K) (Fintype.card I) (Fintype.card O)),
    c.FanInAtMost 2 ∧
    c.Computes (affineInterpretation K) (fun x => Matrix.reindex eO eI M *ᵥ x) ∧
    c.multiarySize ≤ s

private theorem realizableAtMost_iff_of_equiv {O I : Type*} [Fintype O] [Fintype I]
    {m n : ℕ} (eO : O ≃ Fin m) (eI : I ≃ Fin n) (M : Matrix O I K) (s : ℕ) :
    RealizableAtMost M s ↔
      ∃ c : Circuit (affineSignature K) n m,
        c.FanInAtMost 2 ∧
        c.Computes (affineInterpretation K) (fun x => Matrix.reindex eO eI M *ᵥ x) ∧
        c.multiarySize ≤ s := by
  constructor
  · rintro ⟨eO', eI', c, hfan, hcomp, hmult⟩
    exact exists_affineCircuit_reindex eO' eI' eO eI M ⟨c, hfan, hcomp, hmult⟩
  · intro h
    refine ⟨Fintype.equivFin O, Fintype.equivFin I, ?_⟩
    exact exists_affineCircuit_reindex eO eI (Fintype.equivFin O) (Fintype.equivFin I) M h

private theorem exists_realizableAtMost {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O I K) : ∃ s, RealizableAtMost M s := by
  let eO := Fintype.equivFin O
  let eI := Fintype.equivFin I
  obtain ⟨c, hfan, hcomp, hmult⟩ := exists_affineCircuit_fin (Matrix.reindex eO eI M)
  exact ⟨Fintype.card O * Fintype.card I, eO, eI, c, hfan, hcomp, hmult⟩

open scoped Classical in
/-- Least number of multiary (arity `≥ 2`, hence fan-in-two) gates in a fan-in-two circuit over
`Cslib.Circuits.affineSignature K` computing `x ↦ M *ᵥ x` (under any enumeration of `I` and `O`).
Constants (arity `0`) and unary scalings (arity `1`) are free. -/
noncomputable def linearComplexity {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O I K) : ℕ :=
  Nat.find (p := RealizableAtMost M) (exists_realizableAtMost M)

private theorem realizableAtMost_linearComplexity {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O I K) : RealizableAtMost M (linearComplexity M) := by
  classical
  exact Nat.find_spec (p := RealizableAtMost M) (exists_realizableAtMost M)

private theorem linearComplexity_le_iff_realizable {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O I K) (s : ℕ) : linearComplexity M ≤ s ↔ RealizableAtMost M s := by
  constructor
  · intro h
    obtain ⟨eO, eI, c, hfan, hcomp, hmult⟩ := realizableAtMost_linearComplexity M
    exact ⟨eO, eI, c, hfan, hcomp, hmult.trans h⟩
  · intro h
    classical
    exact Nat.find_min' _ h

/-- A `Fin`-indexed matrix has `linearComplexity M ≤ s` iff some fan-in-two circuit over
`affineSignature K` computes `x ↦ M *ᵥ x` with at most `s` multiary gates. -/
theorem linearComplexity_le_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (s : ℕ) :
    linearComplexity M ≤ s ↔
      ∃ c : Circuit (affineSignature K) n m,
        c.FanInAtMost 2 ∧
        c.Computes (affineInterpretation K) (fun x => M *ᵥ x) ∧
        c.multiarySize ≤ s := by
  have hre : Matrix.reindex (Equiv.refl (Fin m)) (Equiv.refl (Fin n)) M = M := by
    ext o i; rfl
  simpa only [hre] using
    (linearComplexity_le_iff_realizable M s).trans
      (realizableAtMost_iff_of_equiv (Equiv.refl (Fin m)) (Equiv.refl (Fin n)) M s)

/-- Any fan-in-two affine circuit computing `x ↦ M *ᵥ x` upper-bounds `linearComplexity M` by its
multiary size (and hence by its `innerSize` and `size`). -/
theorem linearComplexity_le_multiarySize {m n : ℕ} {M : Matrix (Fin m) (Fin n) K}
    (c : Circuit (affineSignature K) n m) (hfan : c.FanInAtMost 2)
    (hc : c.Computes (affineInterpretation K) (fun x => M *ᵥ x)) :
    linearComplexity M ≤ c.multiarySize :=
  (linearComplexity_le_iff M c.multiarySize).mpr ⟨c, hfan, hc, le_rfl⟩

/-! ### Embedding `{0, +}` additive circuits -/

private def additiveToAffineHom :
    Additive.signature.Hom (affineSignature K) where
  toFun
    | .zero => ⟨0, Fin.elim0, 0⟩
    | .add => ⟨2, ![1, 1], 0⟩
  arity_eq op := by cases op <;> rfl

private instance additiveToAffineHom_preserves :
    (additiveToAffineHom (K := K)).Preserves
      (Additive.interpretation K) (affineInterpretation K) where
  interpret_eq op x := by
    cases op with
    | zero =>
      change (∑ i : Fin 0, Fin.elim0 i * x i + 0) = 0
      simp
    | add =>
      change (∑ i : Fin 2, (![1, 1] : Fin 2 → K) i * x i + 0) = x 0 + x 1
      simp [Fin.sum_univ_two]

/-- Every `{0, +}` additive circuit computing `x ↦ M *ᵥ x` translates gate-for-gate to a
fan-in-two affine circuit with `multiarySize = c.innerSize`, so
`linearComplexity M ≤ c.innerSize`. -/
theorem linearComplexity_le_additive_innerSize {m n : ℕ} {M : Matrix (Fin m) (Fin n) K}
    (c : Circuit Additive.signature n m)
    (hc : c.Computes (Additive.interpretation K) (fun x => M *ᵥ x)) :
    linearComplexity M ≤ c.innerSize := by
  have hfan : c.FanInAtMost 2 :=
    c.fanInAtMost_of_forall_arity_le fun op => by cases op <;> decide
  have hinner : c.multiarySize = c.innerSize :=
    c.multiarySize_eq_innerSize_of_forall_arity_ne_one fun op => by cases op <;> decide
  have h := linearComplexity_le_multiarySize (c.mapOp (additiveToAffineHom (K := K)))
    ((Circuit.fanInAtMost_mapOp (c := c) 2).mpr hfan) hc.mapOp
  rwa [multiarySize_mapOp, hinner] at h

/-! ### Closure rules for `linearComplexity` -/

/-- Index permutations preserve `linearComplexity`. -/
theorem linearComplexity_reindex {O I O' I' : Type*}
    [Fintype O] [Fintype I] [Fintype O'] [Fintype I']
    (M : Matrix O I K) (eO : O ≃ O') (eI : I ≃ I') :
    linearComplexity (Matrix.reindex eO eI M) = linearComplexity M := by
  have hiff (s : ℕ) : RealizableAtMost (Matrix.reindex eO eI M) s ↔ RealizableAtMost M s := by
    rw [realizableAtMost_iff_of_equiv (eO.symm.trans (Fintype.equivFin O))
          (eI.symm.trans (Fintype.equivFin I)),
        realizableAtMost_iff_of_equiv (Fintype.equivFin O) (Fintype.equivFin I)]
    have heq : Matrix.reindex (eO.symm.trans (Fintype.equivFin O))
        (eI.symm.trans (Fintype.equivFin I)) (Matrix.reindex eO eI M) =
        Matrix.reindex (Fintype.equivFin O) (Fintype.equivFin I) M := by
      ext o i
      simp [Matrix.reindex_apply]
    rw [heq]
  apply le_antisymm
  · exact (linearComplexity_le_iff_realizable _ _).mpr
      ((hiff _).mpr (realizableAtMost_linearComplexity M))
  · exact (linearComplexity_le_iff_realizable _ _).mpr
      ((hiff _).mp (realizableAtMost_linearComplexity _))

/-- Row selection and injective column restriction do not increase `linearComplexity`. -/
theorem linearComplexity_submatrix_le {O I O' I' : Type*}
    [Fintype O] [Fintype I] [Fintype O'] [Fintype I']
    (M : Matrix O I K) (fo : O' → O) (fi : I' ↪ I) :
    linearComplexity (M.submatrix fo fi) ≤ linearComplexity M := by
  classical
  let eO := Fintype.equivFin O
  let eI := Fintype.equivFin I
  let eO' := Fintype.equivFin O'
  let eI' := Fintype.equivFin I'
  obtain ⟨c, hfan, hcomp, hmult⟩ :=
    (realizableAtMost_iff_of_equiv eO eI M _).mp (realizableAtMost_linearComplexity M)
  refine (linearComplexity_le_iff_realizable _ _).mpr
    ((realizableAtMost_iff_of_equiv eO' eI' _ _).mpr ?_)
  let fiFin : Fin (Fintype.card I') ↪ Fin (Fintype.card I) :=
    eI'.symm.toEmbedding.trans (fi.trans eI.toEmbedding)
  let inMap : Fin (Fintype.card I) → Option (K × Fin (Fintype.card I')) :=
    Function.extend fiFin (fun i => some (1, i)) (fun _ => none)
  let foFin : Fin (Fintype.card O') → Fin (Fintype.card O) := eO ∘ fo ∘ eO'.symm
  let c' := (c.comp (scaledOptionWiring inMap)).comapOutputs foFin
  refine ⟨c', hfan.comp ((fanInAtMost_one_scaledOptionWiring inMap).mono (by decide)),
    fun x => funext fun o => ?_, ?_⟩
  · rw [Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_comp, hcomp]
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, foFin,
      Function.comp_apply, Equiv.symm_apply_apply]
    have hval (j : Fin (Fintype.card I)) :
        (scaledOptionWiring inMap).eval (affineInterpretation K) x j =
          Function.extend fiFin x (fun _ => 0) j := by
      rw [eval_scaledOptionWiring]
      by_cases hj : ∃ i, fiFin i = j
      · obtain ⟨i, rfl⟩ := hj
        simp [inMap, fiFin.injective.extend_apply]
      · simp [inMap, Function.extend_apply' _ _ _ hj]
    simp_rw [hval]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fiFin))]
    · rw [Finset.sum_image (fun _ _ _ _ h => fiFin.injective h)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fiFin.injective.extend_apply]
      simp only [fiFin, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Equiv.symm_apply_apply]
    · intro j _ hj
      rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ =>
        hj (hi ▸ Finset.mem_image_of_mem fiFin (Finset.mem_univ i)), mul_zero]
  · change (c.comp (scaledOptionWiring inMap)).multiarySize ≤ linearComplexity M
    rw [multiarySize_comp, multiarySize_scaledOptionWiring, zero_add]
    exact hmult

/-- Matrix multiplication is subadditive under `linearComplexity`. -/
theorem linearComplexity_mul_le {O J I : Type*} [Fintype O] [Fintype J] [Fintype I]
    (M : Matrix O J K) (N : Matrix J I K) :
    linearComplexity (M * N) ≤ linearComplexity M + linearComplexity N := by
  let eO := Fintype.equivFin O
  let eJ := Fintype.equivFin J
  let eI := Fintype.equivFin I
  obtain ⟨cM, hfanM, hcompM, hmultM⟩ :=
    (realizableAtMost_iff_of_equiv eO eJ M _).mp (realizableAtMost_linearComplexity M)
  obtain ⟨cN, hfanN, hcompN, hmultN⟩ :=
    (realizableAtMost_iff_of_equiv eJ eI N _).mp (realizableAtMost_linearComplexity N)
  refine (linearComplexity_le_iff_realizable _ _).mpr
    ((realizableAtMost_iff_of_equiv eO eI _ _).mpr ?_)
  refine ⟨cM.comp cN, hfanM.comp hfanN, fun x => ?_, ?_⟩
  · rw [Circuit.eval_comp, hcompN, hcompM]
    dsimp only
    rw [Matrix.mulVec_mulVec]
    congr 1
    ext o i
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Fintype.sum_equiv eJ _ _ fun j => by simp).symm
  · rw [multiarySize_comp]
    omega

private theorem linearComplexity_fromBlocks_zero {O₁ I₁ O₂ I₂ : Type*}
    [Fintype O₁] [Fintype I₁] [Fintype O₂] [Fintype I₂]
    (M₁ : Matrix O₁ I₁ K) (M₂ : Matrix O₂ I₂ K) :
    linearComplexity (Matrix.fromBlocks M₁ 0 0 M₂) ≤
      linearComplexity M₁ + linearComplexity M₂ := by
  let eO₁ := Fintype.equivFin O₁
  let eI₁ := Fintype.equivFin I₁
  let eO₂ := Fintype.equivFin O₂
  let eI₂ := Fintype.equivFin I₂
  obtain ⟨c₁, hfan₁, hcomp₁, hmult₁⟩ :=
    (realizableAtMost_iff_of_equiv eO₁ eI₁ M₁ _).mp (realizableAtMost_linearComplexity M₁)
  obtain ⟨c₂, hfan₂, hcomp₂, hmult₂⟩ :=
    (realizableAtMost_iff_of_equiv eO₂ eI₂ M₂ _).mp (realizableAtMost_linearComplexity M₂)
  let eO := (eO₁.sumCongr eO₂).trans finSumFinEquiv
  let eI := (eI₁.sumCongr eI₂).trans finSumFinEquiv
  refine (linearComplexity_le_iff_realizable _ _).mpr
    ((realizableAtMost_iff_of_equiv eO eI _ _).mpr ?_)
  refine ⟨c₁.parallel c₂, fanInAtMost_parallel hfan₁ hfan₂, fun x => funext fun o => ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective o
    rw [Circuit.eval_parallel]
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, eO, eI,
      Equiv.symm_trans_apply, Equiv.symm_apply_apply]
    rw [Fintype.sum_equiv finSumFinEquiv.symm _
      (fun t => Matrix.fromBlocks M₁ 0 0 M₂ ((eO₁.sumCongr eO₂).symm s)
        ((eI₁.sumCongr eI₂).symm t) * x (finSumFinEquiv t))
      (fun j => by rw [finSumFinEquiv.apply_symm_apply])]
    rw [Fintype.sum_sum_type]
    cases s with
    | inl o₁ =>
      simp only [finSumFinEquiv_apply_left, Fin.append_left, Equiv.sumCongr_symm,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [hcomp₁]
      rfl
    | inr o₂ =>
      simp only [finSumFinEquiv_apply_right, Fin.append_right, Equiv.sumCongr_symm,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
      rw [hcomp₂]
      rfl
  · rw [multiarySize_parallel]
    exact Nat.add_le_add hmult₁ hmult₂

private def blockStepEquiv (X : Type*) (k : ℕ) : (X × Fin k) ⊕ X ≃ X × Fin (k + 1) where
  toFun := Sum.elim (fun p => (p.1, p.2.castSucc)) (fun x => (x, Fin.last k))
  invFun := fun p => Fin.lastCases (Sum.inr p.1) (fun t => Sum.inl (p.1, t)) p.2
  left_inv s := by cases s <;> simp
  right_inv := fun ⟨x, t⟩ => Fin.lastCases (by simp) (fun _ => by simp) t

/-- Block-diagonal copies of a matrix multiply the gate budget by the block count. -/
theorem linearComplexity_blockDiagonal_le {O I : Type*} [Fintype O] [Fintype I]
    (T : Type*) [Fintype T] [DecidableEq T] (M : Matrix O I K) :
    linearComplexity (Matrix.blockDiagonal fun _ : T => M) ≤
      Fintype.card T * linearComplexity M := by
  have hre : Matrix.blockDiagonal (fun _ : T => M) =
      Matrix.reindex ((Equiv.refl O).prodCongr (Fintype.equivFin T).symm)
        ((Equiv.refl I).prodCongr (Fintype.equivFin T).symm)
        (Matrix.blockDiagonal fun _ : Fin (Fintype.card T) => M) := by
    ext ⟨o, t⟩ ⟨i, t'⟩
    simp [Matrix.blockDiagonal_apply]
  rw [hre, linearComplexity_reindex]
  induction Fintype.card T with
  | zero =>
    refine (linearComplexity_le_iff_realizable _ _).mpr
      ((realizableAtMost_iff_of_equiv (Equiv.equivOfIsEmpty (O × Fin 0) (Fin 0))
        (Equiv.equivOfIsEmpty (I × Fin 0) (Fin 0)) _ _).mpr ?_)
    exact ⟨Circuit.wiring (affineSignature K) Fin.elim0, Circuit.fanInAtMost_wiring _ _,
      fun _ => funext fun o => o.elim0, by simp⟩
  | succ k ih =>
    have hstep : Matrix.blockDiagonal (fun _ : Fin (k + 1) => M) =
        Matrix.reindex (blockStepEquiv O k) (blockStepEquiv I k)
          (Matrix.fromBlocks (Matrix.blockDiagonal fun _ : Fin k => M) 0 0 M) := by
      ext ⟨o, t⟩ ⟨i, t'⟩
      refine Fin.lastCases ?_ (fun t => ?_) t <;> refine Fin.lastCases ?_ (fun t' => ?_) t' <;>
        simp [blockStepEquiv, Matrix.reindex_apply, Matrix.blockDiagonal_apply,
          Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
    rw [hstep, linearComplexity_reindex, Nat.succ_mul]
    exact (linearComplexity_fromBlocks_zero _ _).trans (Nat.add_le_add ih le_rfl)

end Realization

/-! ### Diagonal scaling -/

/-- Diagonal input and output scaling can be absorbed into zero-multiary-size unary layers. -/
theorem linearComplexity_diagonal_le {K O I : Type*} [CommSemiring K]
    [Fintype O] [Fintype I] (M : Matrix O I K) (b : O → K) (a : I → K) :
    linearComplexity (Matrix.of fun o i => b o * (a i * M o i)) ≤ linearComplexity M := by
  let eO := Fintype.equivFin O
  let eI := Fintype.equivFin I
  obtain ⟨c, hfan, hcomp, hmult⟩ :=
    (realizableAtMost_iff_of_equiv eO eI M _).mp (realizableAtMost_linearComplexity M)
  refine (linearComplexity_le_iff_realizable _ _).mpr
    ((realizableAtMost_iff_of_equiv eO eI _ _).mpr ?_)
  let pre := scaledOptionWiring (fun i : Fin (Fintype.card I) => some (a (eI.symm i), i))
  let post := scaledOptionWiring (fun o : Fin (Fintype.card O) => some (b (eO.symm o), o))
  refine ⟨post.comp (c.comp pre),
    ((fanInAtMost_one_scaledOptionWiring _).mono (by decide)).comp
      (hfan.comp ((fanInAtMost_one_scaledOptionWiring _).mono (by decide))),
    fun x => funext fun o => ?_, ?_⟩
  · rw [Circuit.eval_comp, eval_scaledOptionWiring, Circuit.eval_comp, hcomp]
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply, pre, eval_scaledOptionWiring, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm (M _ _), mul_assoc, mul_assoc]
  · rw [multiarySize_comp, multiarySize_comp, multiarySize_scaledOptionWiring,
      multiarySize_scaledOptionWiring, zero_add, add_zero]
    exact hmult

/-! ### Base change along a semiring homomorphism -/

section BaseChange

variable {R S : Type*} [Semiring R] [Semiring S] {n : ℕ}

private def affineMapHom (φ : R →+* S) : (affineSignature R).Hom (affineSignature S) where
  toFun o := ⟨o.arity, φ ∘ o.coeffs, φ o.const⟩
  arity_eq _ := rfl

private def Program.affineCoeff :
    {g : ℕ} → Program (affineSignature R) n g → Wire n g → Fin n → R
  | _, .empty, .input i, j => if j = i then 1 else 0
  | _, .empty, .gate k, _ => k.elim0
  | _, .gate p _, .input i, j => p.affineCoeff (.input i) j
  | _, .gate p line, .gate k, j =>
    Fin.lastCases (∑ a, line.op.coeffs a * p.affineCoeff (line.wires a) j)
      (fun k' => p.affineCoeff (.gate k') j) k

private def Program.affineConst :
    {g : ℕ} → Program (affineSignature R) n g → Wire n g → R
  | _, .empty, .input _ => 0
  | _, .empty, .gate k => k.elim0
  | _, .gate p _, .input i => p.affineConst (.input i)
  | _, .gate p line, .gate k =>
    Fin.lastCases (∑ a, line.op.coeffs a * p.affineConst (line.wires a) + line.op.const)
      (fun k' => p.affineConst (.gate k')) k

private theorem Program.affineCoeff_castSucc {g : ℕ} (p : Program (affineSignature R) n g)
    (line : Line (affineSignature R) n g) (w : Wire n g) (j : Fin n) :
    (p.gate line).affineCoeff w.castSucc j = p.affineCoeff w j := by
  cases w with
  | input i => rfl
  | gate k => simp [affineCoeff]

private theorem Program.affineConst_castSucc {g : ℕ} (p : Program (affineSignature R) n g)
    (line : Line (affineSignature R) n g) (w : Wire n g) :
    (p.gate line).affineConst w.castSucc = p.affineConst w := by
  cases w with
  | input i => rfl
  | gate k => simp [affineConst]

private theorem Program.trace_eq_affine {g : ℕ}
    (p : Program (affineSignature R) n g) (x : Fin n → R) (w : Wire n g) :
    p.trace (affineInterpretation R) x w =
      ∑ j, p.affineCoeff w j * x j + p.affineConst w := by
  induction p with
  | empty =>
    cases w with
    | input i =>
      simp only [Program.trace_input, affineCoeff, affineConst, add_zero, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    | gate k => exact k.elim0
  | gate p line ih =>
    refine Wire.lastCases ?_ (fun w' => ?_) w
    · rw [Program.trace_gate_last]
      simp only [affineInterpretation, affineCoeff, affineConst, Fin.lastCases_last, ih,
        mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, add_assoc]
    · rw [Program.trace_gate_castSucc, Program.affineConst_castSucc]
      simp_rw [Program.affineCoeff_castSucc]
      exact ih w'

private theorem Program.affineCoeff_mapOp {g : ℕ}
    (φ : R →+* S) (p : Program (affineSignature R) n g) (w : Wire n g) (j : Fin n) :
    (p.mapOp (affineMapHom φ)).affineCoeff w j = φ (p.affineCoeff w j) := by
  induction p with
  | empty =>
    cases w with
    | input i =>
      by_cases h : j = i <;> simp [affineCoeff, h]
    | gate k => exact k.elim0
  | gate p line ih =>
    obtain ⟨⟨k, a, b⟩, wires⟩ := line
    refine Wire.lastCases ?_ (fun w' => ?_) w
    · simp only [Program.mapOp_gate, affineCoeff, Fin.lastCases_last, Line.mapOp_op,
        Line.mapOp_wires, affineMapHom, Signature.Hom.toFun_eq_coe, map_sum, map_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      change φ (a t) * (p.mapOp (affineMapHom φ)).affineCoeff (wires t) j = _
      rw [ih (wires t)]
    · rw [Program.mapOp_gate, Program.affineCoeff_castSucc, Program.affineCoeff_castSucc]
      exact ih w'

private theorem Program.affineConst_mapOp {g : ℕ}
    (φ : R →+* S) (p : Program (affineSignature R) n g) (w : Wire n g) :
    (p.mapOp (affineMapHom φ)).affineConst w = φ (p.affineConst w) := by
  induction p with
  | empty =>
    cases w with
    | input _ => simp [affineConst]
    | gate k => exact k.elim0
  | gate p line ih =>
    obtain ⟨⟨k, a, b⟩, wires⟩ := line
    refine Wire.lastCases ?_ (fun w' => ?_) w
    · simp only [Program.mapOp_gate, affineConst, Fin.lastCases_last, Line.mapOp_op,
        Line.mapOp_wires, affineMapHom, Signature.Hom.toFun_eq_coe, map_add, map_sum, map_mul]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      change φ (a t) * (p.mapOp (affineMapHom φ)).affineConst (wires t) = _
      rw [ih (wires t)]
    · rw [Program.mapOp_gate, Program.affineConst_castSucc, Program.affineConst_castSucc]
      exact ih w'

/-- Applying a semiring homomorphism entrywise to a matrix does not increase `linearComplexity`. -/
theorem linearComplexity_map_le {O I : Type*} [Fintype O] [Fintype I]
    (M : Matrix O I R) (φ : R →+* S) :
    linearComplexity (M.map φ) ≤ linearComplexity M := by
  let eO := Fintype.equivFin O
  let eI := Fintype.equivFin I
  obtain ⟨c, hfan, hcomp, hmult⟩ :=
    (realizableAtMost_iff_of_equiv eO eI M _).mp (realizableAtMost_linearComplexity M)
  refine (linearComplexity_le_iff_realizable _ _).mpr
    ((realizableAtMost_iff_of_equiv eO eI _ _).mpr ?_)
  refine ⟨c.mapOp (affineMapHom φ), (Circuit.fanInAtMost_mapOp (c := c) 2).mpr hfan,
    fun y => funext fun o => ?_, by rwa [multiarySize_mapOp]⟩
  have hconst : c.program.affineConst (c.outputs o) = 0 := by
    have h0 := congrFun (hcomp 0) o
    change c.program.trace (affineInterpretation R) 0 (c.outputs o) = _ at h0
    rw [c.program.trace_eq_affine] at h0
    simpa [Matrix.mulVec_zero] using h0
  have hcoeff (j : Fin (Fintype.card I)) :
      c.program.affineCoeff (c.outputs o) j = (Matrix.reindex eO eI M) o j := by
    have hj := congrFun (hcomp (Pi.single j 1)) o
    change c.program.trace (affineInterpretation R) (Pi.single j 1) (c.outputs o) = _ at hj
    rw [c.program.trace_eq_affine, hconst, add_zero] at hj
    simpa [Matrix.mulVec_single_one, Pi.single_apply, mul_ite] using hj
  change (c.program.mapOp (affineMapHom φ)).trace (affineInterpretation S) y (c.outputs o) = _
  rw [Program.trace_eq_affine, Program.affineConst_mapOp, hconst, map_zero, add_zero]
  simp only [Program.affineCoeff_mapOp, hcoeff, Matrix.mulVec, dotProduct, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.map_apply]

end BaseChange

end Cslib.Circuits
