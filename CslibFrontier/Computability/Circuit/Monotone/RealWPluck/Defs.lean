/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Foundations.Data.ENat.IInf

/-!
# Core Definitions for Weighted-Max Spread Plucking and Monotone Real Circuits

Defines the foundational objects for exponentially sharp monotone real circuit and Triangle-DAG
lower bounds via deterministic locally-pruned weighted-max spread plucking (`WPluck`)
[AlweissLovettWuZhang2021], [CavalarKumarRossman2022], [HrubesPudlak2018]:

1. **Spread and unspread set families:** `IsSpread` and `IsUnspread` on `Finset U`.
2. **Tropical weighted-max families and `WPluck` traces:** `WeightedFamily`,
   `WeightedFamily.eval`, `WeightedFamily.IsPruned`, `familyPotential`, `IsMonotoneGate`,
   `WeightedFamily.combine`, `WPluckTrace`, `pairUnionFamily`, `kUnionFamily`, `sizeLayer`,
   and the recursive intersection-counting coefficient `interBoundA`.
3. **Fan-in-`k` monotone real circuits and Triangle-DAGs:** `Wire`, `MonotoneRealCircuit`
   (arbitrary fan-in `k` and arbitrary coordinatewise non-decreasing real gates `ℝ^k → ℝ`,
   allowing size `S = 0`), `Separates`, `ComputesBoolFn`, `TriSource`, `TriangleDAG`,
   `minMonotoneRealCircuitSize`, and `minTriangleDAGSize`.

## Main definitions

* `Cslib.Circuits.Monotone.RealWPluck.IsSpread`,
  `Cslib.Circuits.Monotone.RealWPluck.IsUnspread`: `r`-spread and `r`-unspread finite set families
  of width at most `ℓ`.
* `Cslib.Circuits.Monotone.RealWPluck.WeightedFamily`,
  `Cslib.Circuits.Monotone.RealWPluck.WeightedFamily.eval`,
  `Cslib.Circuits.Monotone.RealWPluck.WeightedFamily.IsPruned`,
  `Cslib.Circuits.Monotone.RealWPluck.WeightedFamily.combine`,
  `Cslib.Circuits.Monotone.RealWPluck.WPluckTrace`: tropical weighted-max real functions, exact
  `k`-ary gate combination, and deterministic `WPluck` traces.
* `Cslib.Circuits.Monotone.RealWPluck.interBoundA`: recursive fan-in-`k` intersection-counting
  bound `A_j(ℓ, t)`.
* `Cslib.Circuits.Monotone.RealWPluck.MonotoneRealCircuit`,
  `Cslib.Circuits.Monotone.RealWPluck.MonotoneRealCircuit.eval_mono`,
  `Cslib.Circuits.Monotone.RealWPluck.TriangleDAG`,
  `Cslib.Circuits.Monotone.RealWPluck.minMonotoneRealCircuitSize`,
  `Cslib.Circuits.Monotone.RealWPluck.minTriangleDAGSize`: fan-in-`k` monotone real circuits,
  Triangle-DAGs, and their `ℕ∞`-valued minimum sizes (`⊤` when no separator/cover exists).

## References

* [R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower
  lemma*][AlweissLovettWuZhang2021]
* [B. P. Cavalar, M. Kumar, and B. Rossman, *Monotone circuit lower bounds from robust
  sunflowers*][CavalarKumarRossman2022]
* [P. Hrubeš and P. Pudlák, *A note on monotone real circuits*][HrubesPudlak2018]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

open scoped BigOperators

/-! ### Spread and unspread set families -/

/-- A nonempty family `H ⊆ 2^U` of sets of size at most `ℓ` is `r`-spread if for every `S ⊆ U`,
`|{A ∈ H : S ⊆ A}| ≤ r^{-|S|} * |H|`. -/
@[expose] def IsSpread {U : Type*} [DecidableEq U] (r : ℝ) (ℓ : ℕ)
    (H : Finset (Finset U)) : Prop :=
  H.Nonempty ∧
  (∀ A ∈ H, A.card ≤ ℓ) ∧
  ∀ S : Finset U, ((H.filter (fun A => S ⊆ A)).card : ℝ) ≤ (r ^ S.card)⁻¹ * (H.card : ℝ)

/-- A family `D ⊆ 2^U` of width at most `ℓ` is `r`-unspread if for every `K ⊆ U` and every
integer `s ∈ (|K|, ℓ]`, `|{T ∈ D : |T| = s ∧ K ⊆ T}| < r^{s - |K|}`. -/
@[expose] def IsUnspread {U : Type*} [DecidableEq U] (r : ℝ) (ℓ : ℕ)
    (D : Finset (Finset U)) : Prop :=
  (∀ T ∈ D, T.card ≤ ℓ) ∧
  ∀ (K : Finset U) (s : ℕ), K.card < s → s ≤ ℓ →
    ((D.filter (fun T => T.card = s ∧ K ⊆ T)).card : ℝ) < r ^ (s - K.card)

/-! ### Tropical weighted-max families, `WPluck`, and intersection counting -/

/-- A weighted family on a finite universe `U` is a finite collection `dom ⊆ 2^U` containing `∅`
together with real weights `weight : Finset U → ℝ`. -/
structure WeightedFamily (U : Type*) [DecidableEq U] where
  /-- Domain `dom(F) ⊆ 2^U`. -/
  dom : Finset (Finset U)
  /-- The empty set always belongs to `dom(F)`. -/
  empty_mem : ∅ ∈ dom
  /-- Weight assignment `α_T`. -/
  weight : Finset U → ℝ

/-- The tropical weighted-max monotone real function
`F_F(x) = max { α_T : T ∈ dom(F), T ⊆ x }`. -/
@[expose] noncomputable def WeightedFamily.eval {U : Type*} [DecidableEq U]
    (F : WeightedFamily U) (x : Finset U) : ℝ :=
  (F.dom.filter (fun T => T ⊆ x)).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨F.empty_mem, Finset.empty_subset x⟩⟩ F.weight

/-- Every set `T ∈ F.dom` contained in `x` lower-bounds `F.eval x` by `F.weight T`. -/
theorem WeightedFamily.le_eval {U : Type*} [DecidableEq U] {F : WeightedFamily U}
    {T x : Finset U} (hT : T ∈ F.dom) (hTx : T ⊆ x) : F.weight T ≤ F.eval x :=
  Finset.le_sup' F.weight (Finset.mem_filter.mpr ⟨hT, hTx⟩)

/-- `F.eval x ≤ c` iff every `T ∈ F.dom` contained in `x` satisfies `F.weight T ≤ c`. -/
theorem WeightedFamily.eval_le_iff {U : Type*} [DecidableEq U] {F : WeightedFamily U}
    {x : Finset U} {c : ℝ} :
    F.eval x ≤ c ↔ ∀ T ∈ F.dom, T ⊆ x → F.weight T ≤ c :=
  ⟨fun h _ hT hTx => (F.le_eval hT hTx).trans h,
   fun h => Finset.sup'_le _ _ fun T hT =>
     let ⟨hTdom, hTx⟩ := Finset.mem_filter.mp hT; h T hTdom hTx⟩

/-- The maximum defining `F.eval x` is attained by some `T ∈ F.dom` contained in `x`. -/
theorem WeightedFamily.exists_eq_eval {U : Type*} [DecidableEq U]
    (F : WeightedFamily U) (x : Finset U) :
    ∃ T ∈ F.dom, T ⊆ x ∧ F.eval x = F.weight T := by
  obtain ⟨T, hT, hEq⟩ := Finset.exists_mem_eq_sup' (s := F.dom.filter (fun T => T ⊆ x))
    ⟨∅, Finset.mem_filter.mpr ⟨F.empty_mem, Finset.empty_subset x⟩⟩ F.weight
  obtain ⟨hTdom, hTx⟩ := Finset.mem_filter.mp hT
  exact ⟨T, hTdom, hTx, hEq⟩

/-- `c ≤ F.eval x` iff some `T ∈ F.dom` contained in `x` satisfies `c ≤ F.weight T`. -/
theorem WeightedFamily.le_eval_iff {U : Type*} [DecidableEq U] {F : WeightedFamily U}
    {x : Finset U} {c : ℝ} :
    c ≤ F.eval x ↔ ∃ T ∈ F.dom, T ⊆ x ∧ c ≤ F.weight T := by
  constructor
  · intro hc
    obtain ⟨T, hT, hTx, hEq⟩ := F.exists_eq_eval x
    exact ⟨T, hT, hTx, hEq ▸ hc⟩
  · rintro ⟨T, hT, hTx, hc⟩
    exact hc.trans (F.le_eval hT hTx)

/-- Pointwise evaluation monotonicity when `F₁.dom ⊆ F₂.dom` and `F₁.weight ≤ F₂.weight` on
`F₁.dom`. -/
theorem WeightedFamily.eval_le_of_dom_subset {U : Type*} [DecidableEq U]
    {F₁ F₂ : WeightedFamily U} (hdom : F₁.dom ⊆ F₂.dom)
    (hw : ∀ T ∈ F₁.dom, F₁.weight T ≤ F₂.weight T) (x : Finset U) :
    F₁.eval x ≤ F₂.eval x :=
  F₁.eval_le_iff.mpr fun T hT hTx => (hw T hT).trans (F₂.le_eval (hdom hT) hTx)

/-- A weighted family `F` is pruned if no proper subset `K ⊂ T` in `dom(F)` has `α_K ≥ α_T`. -/
@[expose] def WeightedFamily.IsPruned {U : Type*} [DecidableEq U]
    (F : WeightedFamily U) : Prop :=
  ∀ K ∈ F.dom, ∀ T ∈ F.dom, K ⊂ T → F.weight K < F.weight T

/-- Total-size potential `Φ(D) = ∑_{T ∈ D} |T|` of a finite set family. -/
@[expose] def familyPotential {U : Type*} (D : Finset (Finset U)) : ℕ :=
  ∑ T ∈ D, T.card

/-- Coordinatewise non-decreasing `k`-ary real gate `φ : (Fin k → ℝ) → ℝ`. -/
@[expose] def IsMonotoneGate (k : ℕ) (φ : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ a b : Fin k → ℝ, (∀ i, a i ≤ b i) → φ a ≤ φ b

/-- Exact `k`-ary weighted-max gate combination `⋆_φ(F_1, ..., F_k)`. -/
@[expose] noncomputable def WeightedFamily.combine {U : Type*} [DecidableEq U]
    (k : ℕ) (φ : (Fin k → ℝ) → ℝ) (F : Fin k → WeightedFamily U) : WeightedFamily U where
  dom := (Fintype.piFinset (fun i : Fin k => (F i).dom)).image
    (fun ts => Finset.biUnion Finset.univ ts)
  empty_mem := by
    refine Finset.mem_image.mpr ⟨fun _ => ∅, ?_, ?_⟩
    · exact Fintype.mem_piFinset.mpr fun i => (F i).empty_mem
    · ext a
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.notMem_empty, and_false, exists_false]
  weight T :=
    if h : ((Fintype.piFinset (fun i : Fin k => (F i).dom)).filter
        (fun ts => Finset.biUnion Finset.univ ts = T)).Nonempty then
      ((Fintype.piFinset (fun i : Fin k => (F i).dom)).filter
        (fun ts => Finset.biUnion Finset.univ ts = T)).sup' h
        (fun ts => φ (fun i => (F i).weight (ts i)))
    else 0

/-- A complete deterministic trace of `L ≤ Φ(F_init)` weighted-max spread-plucking steps
(`WPluck`) transforming `F_init` into a pruned `r`-unspread weighted family of width `≤ ℓ`. -/
structure WPluckTrace {U : Type*} [DecidableEq U]
    (ℓ : ℕ) (r : ℝ) (F_init : WeightedFamily U) where
  /-- Number of elementary plucking steps `L`. -/
  steps : ℕ
  /-- Sequence `F^{(0)}, ..., F^{(L)}` of pruned weighted families of width `≤ ℓ`. -/
  seq : Fin (steps + 1) → WeightedFamily U
  /-- Plucked core `K_j` at step `j`. -/
  core : Fin steps → Finset U
  /-- Nonempty `r`-spread upward-error link family `H_j` on `U \ K_j` at step `j`. -/
  link : Fin steps → Finset (Finset U)
  /-- Uniform link set size `t_j ∈ [1, ℓ - |K_j|]`. -/
  linkSize : Fin steps → ℕ
  /-- Plucking threshold weight `θ_j` at step `j`. -/
  theta : Fin steps → ℝ
  /-- Step count bound `L ≤ Φ(F_init)`. -/
  steps_le : steps ≤ familyPotential F_init.dom
  /-- Initial pruning preserves `F_init` identically on all inputs. -/
  init_eval : ∀ x : Finset U, (seq 0).eval x = F_init.eval x
  /-- Every intermediate and final family is pruned. -/
  seq_pruned : ∀ i : Fin (steps + 1), (seq i).IsPruned
  /-- Every intermediate and final family has width `≤ ℓ`. -/
  seq_width : ∀ i : Fin (steps + 1), ∀ T ∈ (seq i).dom, T.card ≤ ℓ
  /-- Every set in `dom(F^{(i)})` is a subset of some original set in `dom(F_init)`. -/
  dom_sub_init : ∀ i : Fin (steps + 1), ∀ T ∈ (seq i).dom, ∃ T₀ ∈ F_init.dom, T ⊆ T₀
  /-- The output family `F^{(L)}` is `r`-unspread. -/
  out_unspread : IsUnspread r ℓ (seq ⟨steps, Nat.lt_succ_self steps⟩).dom
  /-- Zero downward error at every elementary step. -/
  step_mono : ∀ j : Fin steps, ∀ x : Finset U,
    (seq ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).eval x ≤
      (seq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).eval x
  /-- Every core has size `< ℓ`. -/
  core_card_lt : ∀ j : Fin steps, (core j).card < ℓ
  /-- Every link size is at least `1`. -/
  linkSize_ge : ∀ j : Fin steps, 1 ≤ linkSize j
  /-- Every link size satisfies `t_j ≤ ℓ - |K_j|`. -/
  linkSize_le : ∀ j : Fin steps, linkSize j ≤ ℓ - (core j).card
  /-- Every link set `A ∈ H_j` is disjoint from `K_j`. -/
  link_disjoint : ∀ j : Fin steps, ∀ A ∈ link j, Disjoint A (core j)
  /-- Every link set `A ∈ H_j` has exact size `t_j`. -/
  link_uniform : ∀ j : Fin steps, ∀ A ∈ link j, A.card = linkSize j
  /-- Every link family `H_j` is `r`-spread of width `≤ t_j`. -/
  link_spread : ∀ j : Fin steps, IsSpread r (linkSize j) (link j)
  /-- Pointwise upward-error implication at each step `j`. -/
  step_upward : ∀ j : Fin steps, ∀ y : Finset U,
    (seq ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).eval y <
      (seq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).eval y →
    core j ⊆ y ∧ ∀ A ∈ link j, ¬ A ⊆ y
  /-- Plucking thresholds are non-increasing: `θ_0 ≥ θ_1 ≥ ... ≥ θ_{L-1}`. -/
  theta_antitone : ∀ i j : Fin steps, i ≤ j → theta j ≤ theta i
  /-- Plucked cores are pairwise distinct. -/
  core_injective : Function.Injective core

/-- Pairwise union family `{T₁ ∪ T₂ : T₁ ∈ D₁, T₂ ∈ D₂}`. -/
@[expose] def pairUnionFamily {U : Type*} [DecidableEq U]
    (D₁ D₂ : Finset (Finset U)) : Finset (Finset U) :=
  (D₁ ×ˢ D₂).image (fun p => p.1 ∪ p.2)

/-- Membership characterization for `pairUnionFamily`. -/
@[simp]
theorem mem_pairUnionFamily {U : Type*} [DecidableEq U]
    {D₁ D₂ : Finset (Finset U)} {T : Finset U} :
    T ∈ pairUnionFamily D₁ D₂ ↔ ∃ T₁ ∈ D₁, ∃ T₂ ∈ D₂, T₁ ∪ T₂ = T := by
  simp only [pairUnionFamily, Finset.mem_image, Finset.mem_product, Prod.exists]
  grind

/-- `k`-ary union family `U_k = {T₁ ∪ ... ∪ T_k : T_i ∈ D_i}`. -/
@[expose] def kUnionFamily {U : Type*} [DecidableEq U]
    (k : ℕ) (D : Fin k → Finset (Finset U)) : Finset (Finset U) :=
  (Fintype.piFinset D).image (fun ts => Finset.biUnion Finset.univ ts)

/-- Membership characterization for `kUnionFamily`. -/
@[simp]
theorem mem_kUnionFamily {U : Type*} [DecidableEq U] {k : ℕ}
    {D : Fin k → Finset (Finset U)} {T : Finset U} :
    T ∈ kUnionFamily k D ↔
      ∃ ts : Fin k → Finset U, (∀ i, ts i ∈ D i) ∧ Finset.biUnion Finset.univ ts = T := by
  simp only [kUnionFamily, Finset.mem_image, Fintype.mem_piFinset]

/-- Layer of sets of exact cardinality `t`: `D^{(t)} = {T ∈ D : |T| = t}`. -/
@[expose] def sizeLayer {U : Type*} (D : Finset (Finset U)) (t : ℕ) : Finset (Finset U) :=
  D.filter (fun T => T.card = t)

/-- Membership characterization for `sizeLayer`. -/
@[simp]
theorem mem_sizeLayer {U : Type*} {D : Finset (Finset U)} {t : ℕ} {T : Finset U} :
    T ∈ sizeLayer D t ↔ T ∈ D ∧ T.card = t :=
  Finset.mem_filter

/-- Recursive intersection-counting coefficient `A_j(ℓ, t)` for `j ≥ 1`:
`A_1(ℓ, t) = 1[t ≤ ℓ]` and `A_{j+1}(ℓ, t) = ∑_{u = max(0, t-ℓ)}^{min(t, jℓ)} A_j(ℓ, u) 2^u`. -/
@[expose] def interBoundA (ℓ : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, t => if t ≤ ℓ then 1 else 0
  | j + 2, t =>
    ∑ u ∈ Finset.Icc (t - ℓ) (min t ((j + 1) * ℓ)), interBoundA ℓ (j + 1) u * 2 ^ u

/-- Base value `interBoundA ℓ 1 t = if t ≤ ℓ then 1 else 0`. -/
@[simp]
theorem interBoundA_one (ℓ t : ℕ) : interBoundA ℓ 1 t = if t ≤ ℓ then 1 else 0 := rfl

/-! ### Fan-in-`k` monotone real circuits and Triangle-DAGs -/

/-- A wire source for gate `g` in a topological circuit on `N` inputs: a real constant, an input
variable `x_i`, or an earlier internal gate `j < g`. -/
inductive Wire (N g : ℕ) where
  /-- Constant real wire. -/
  | const (c : ℝ) : Wire N g
  /-- Input coordinate wire `x_i ∈ {0, 1}`. -/
  | input (i : Fin N) : Wire N g
  /-- Wire referencing an earlier internal gate `j < g`. -/
  | gate (j : Fin g) : Wire N g

/-- A fan-in-`k` monotone real circuit on `N` Boolean inputs with `S` internal gates (arbitrary
fan-out DAG sharing, arbitrary coordinatewise non-decreasing gates `φ : ℝ^k → ℝ`, allowing
`S = 0`). -/
structure MonotoneRealCircuit (k N S : ℕ) where
  /-- Coordinatewise non-decreasing real function at each internal gate `g : Fin S`. -/
  gateFn : Fin S → (Fin k → ℝ) → ℝ
  /-- Coordinatewise monotonicity of every internal gate. -/
  gateMono : ∀ g : Fin S, IsMonotoneGate k (gateFn g)
  /-- Input wires of each internal gate `g : Fin S` (earlier gates, inputs, or constants). -/
  gateIn : (g : Fin S) → Fin k → Wire N g.val
  /-- Designated output wire of the circuit. -/
  out : Wire N S

/-- Recursive evaluation of the first `m ≤ S` internal gates of a monotone real circuit. -/
@[expose] def MonotoneRealCircuit.evalPrefix {k N S : ℕ} (C : MonotoneRealCircuit k N S)
    (x : Finset (Fin N)) : (m : ℕ) → m ≤ S → Fin m → ℝ
  | 0, _, i => Fin.elim0 i
  | m + 1, hm, i =>
    if hi : i.val < m then
      C.evalPrefix x m (Nat.le_of_succ_le hm) ⟨i.val, hi⟩
    else
      C.gateFn ⟨m, hm⟩ (fun j =>
        match C.gateIn ⟨m, hm⟩ j with
        | Wire.const c => c
        | Wire.input idx => if idx ∈ x then 1 else 0
        | Wire.gate prev => C.evalPrefix x m (Nat.le_of_succ_le hm) prev)

/-- Evaluating `evalPrefix` at `m + 1` on an earlier index `i < m` agrees with prefix `m`. -/
@[simp]
theorem MonotoneRealCircuit.evalPrefix_succ_lt {k N S : ℕ} (C : MonotoneRealCircuit k N S)
    (x : Finset (Fin N)) {m : ℕ} (hm : m + 1 ≤ S) (i : Fin (m + 1)) (hi : i.val < m) :
    C.evalPrefix x (m + 1) hm i = C.evalPrefix x m (Nat.le_of_succ_le hm) ⟨i.val, hi⟩ := by
  simp only [MonotoneRealCircuit.evalPrefix, hi, ↓reduceDIte]

/-- Evaluate a wire `w : Wire N g` (`g ≤ S`) on input `x ⊆ Fin N`. -/
@[expose] def MonotoneRealCircuit.evalWire {k N S : ℕ} (C : MonotoneRealCircuit k N S)
    (x : Finset (Fin N)) {g : ℕ} (hg : g ≤ S) : Wire N g → ℝ
  | Wire.const c => c
  | Wire.input idx => if idx ∈ x then 1 else 0
  | Wire.gate prev => C.evalPrefix x S le_rfl ⟨prev.val, lt_of_lt_of_le prev.isLt hg⟩

/-- Evaluating a constant wire `Wire.const c` returns `c`. -/
@[simp]
theorem MonotoneRealCircuit.evalWire_const {k N S : ℕ} (C : MonotoneRealCircuit k N S)
    (x : Finset (Fin N)) {g : ℕ} (hg : g ≤ S) (c : ℝ) :
    C.evalWire x hg (Wire.const c) = c := rfl

/-- Evaluating an input wire `Wire.input idx` returns the `{0, 1}` indicator of `idx ∈ x`. -/
@[simp]
theorem MonotoneRealCircuit.evalWire_input {k N S : ℕ} (C : MonotoneRealCircuit k N S)
    (x : Finset (Fin N)) {g : ℕ} (hg : g ≤ S) (idx : Fin N) :
    C.evalWire x hg (Wire.input idx) = if idx ∈ x then 1 else 0 := rfl

/-- Evaluate a fan-in-`k` monotone real circuit on input `x ⊆ Fin N`. -/
@[expose] def MonotoneRealCircuit.eval {k N S : ℕ} (C : MonotoneRealCircuit k N S)
    (x : Finset (Fin N)) : ℝ :=
  C.evalWire x le_rfl C.out

private theorem indicator_le_of_subset {N : ℕ} {x y : Finset (Fin N)} (hxy : x ⊆ y) (idx : Fin N) :
    (if idx ∈ x then (1 : ℝ) else 0) ≤ if idx ∈ y then 1 else 0 := by
  split_ifs with hx hy
  · exact le_rfl
  · exact absurd (hxy hx) hy
  · exact zero_le_one
  · exact le_rfl

private theorem MonotoneRealCircuit.evalPrefix_mono {k N S : ℕ}
    (C : MonotoneRealCircuit k N S) {x y : Finset (Fin N)} (hxy : x ⊆ y) :
    ∀ (m : ℕ) (hm : m ≤ S) (i : Fin m),
      C.evalPrefix x m hm i ≤ C.evalPrefix y m hm i
  | 0, _, i => Fin.elim0 i
  | m + 1, hm, i => by
    by_cases hi : i.val < m
    · rw [C.evalPrefix_succ_lt x hm i hi, C.evalPrefix_succ_lt y hm i hi]
      exact C.evalPrefix_mono hxy m (Nat.le_of_succ_le hm) ⟨i.val, hi⟩
    · simp only [MonotoneRealCircuit.evalPrefix, hi, ↓reduceDIte]
      refine C.gateMono ⟨m, hm⟩ _ _ fun j => ?_
      cases C.gateIn ⟨m, hm⟩ j with
      | const _ => exact le_rfl
      | input idx => exact indicator_le_of_subset hxy idx
      | gate prev => exact C.evalPrefix_mono hxy m (Nat.le_of_succ_le hm) prev

/-- Every monotone real circuit is monotone with respect to subset inclusion. -/
theorem MonotoneRealCircuit.eval_mono {k N S : ℕ} (C : MonotoneRealCircuit k N S)
    {x y : Finset (Fin N)} (hxy : x ⊆ y) : C.eval x ≤ C.eval y := by
  rw [MonotoneRealCircuit.eval, MonotoneRealCircuit.eval]
  cases C.out with
  | const _ => exact le_rfl
  | input idx => exact indicator_le_of_subset hxy idx
  | gate prev => exact C.evalPrefix_mono hxy S le_rfl prev

/-- A monotone real circuit `C` separates `U × V` if `C(x) > C(y)` for all `(x, y) ∈ U × V`. -/
@[expose] def Separates {k n S : ℕ} (C : MonotoneRealCircuit k n S)
    (U V : Finset (Finset (Fin n))) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, C.eval y < C.eval x

/-- A monotone real circuit `C` computes a Boolean predicate `f` (at threshold `1`, generalizing
`{0, 1}`-valued exact computation) if `f x → 1 ≤ C(x)` and `¬ f x → C(x) < 1`. -/
@[expose] def ComputesBoolFn {k N S : ℕ} (C : MonotoneRealCircuit k N S)
    (f : Finset (Fin N) → Prop) : Prop :=
  ∀ x : Finset (Fin N), (f x → 1 ≤ C.eval x) ∧ (¬ f x → C.eval x < 1)

/-- Node source in a Triangle-DAG on `n` input variables with `g` earlier internal nodes:
either an input rectangle leaf `R_i` (`Sum.inl i`) or an earlier internal node (`Sum.inr j`). -/
abbrev TriSource (n g : ℕ) := Fin n ⊕ Fin g

/-- A Triangle-DAG of size `S` (internal binary nodes) covering `U × V ⊆ 2^{[n]} × 2^{[n]}`
from input rectangles `R_i = {(x, y) ∈ U × V : i ∈ x ∧ i ∉ y}` [HrubesPudlak2018]. -/
structure TriangleDAG (n S : ℕ) (U V : Finset (Finset (Fin n))) where
  /-- Left child of internal node `g`. -/
  left : (g : Fin S) → TriSource n g.val
  /-- Right child of internal node `g`. -/
  right : (g : Fin S) → TriSource n g.val
  /-- Left-side real function `a_g` defining triangle `T_g = {(x, y) : a_g(x) > b_g(y)}`. -/
  upper : Fin S → Finset (Fin n) → ℝ
  /-- Right-side real function `b_g` defining triangle `T_g`. -/
  lower : Fin S → Finset (Fin n) → ℝ
  /-- Root node of the Triangle-DAG. -/
  out : TriSource n S
  /-- Every internal node satisfies `T_g ⊆ T_{left g} ∪ T_{right g}` on `U × V`. -/
  cover_step : ∀ (g : Fin S), ∀ x ∈ U, ∀ y ∈ V,
    lower g y < upper g x →
    (match left g with
     | Sum.inl i => i ∈ x ∧ i ∉ y
     | Sum.inr j =>
         lower ⟨j.val, lt_trans j.isLt g.isLt⟩ y < upper ⟨j.val, lt_trans j.isLt g.isLt⟩ x) ∨
    (match right g with
     | Sum.inl i => i ∈ x ∧ i ∉ y
     | Sum.inr j =>
         lower ⟨j.val, lt_trans j.isLt g.isLt⟩ y < upper ⟨j.val, lt_trans j.isLt g.isLt⟩ x)
  /-- The root triangle covers all of `U × V`. -/
  cover_root : ∀ x ∈ U, ∀ y ∈ V,
    match out with
    | Sum.inl i => i ∈ x ∧ i ∉ y
    | Sum.inr j => lower j y < upper j x

/-- Minimum size in `ℕ∞` of a fan-in-2 monotone real circuit separating `U × V`, or `⊤` when no
such circuit exists. -/
@[expose] noncomputable def minMonotoneRealCircuitSize {n : ℕ}
    (U V : Finset (Finset (Fin n))) : ℕ∞ :=
  ⨅ S : { S : ℕ // ∃ C : MonotoneRealCircuit 2 n S, Separates C U V }, (S.val : ℕ∞)

/-- Any fan-in-2 monotone real circuit separating `U × V` upper-bounds
`minMonotoneRealCircuitSize U V`. -/
theorem minMonotoneRealCircuitSize_le {n S : ℕ} {U V : Finset (Finset (Fin n))}
    (C : MonotoneRealCircuit 2 n S) (hsep : Separates C U V) :
    minMonotoneRealCircuitSize U V ≤ S :=
  ENat.iInf_subtype_natCast_le (d := fun S => S) ⟨C, hsep⟩

/-- `minMonotoneRealCircuitSize U V = ⊤` iff no fan-in-2 monotone real circuit separates `U × V`. -/
theorem minMonotoneRealCircuitSize_eq_top_iff {n : ℕ} {U V : Finset (Finset (Fin n))} :
    minMonotoneRealCircuitSize U V = ⊤ ↔
      ∀ (S : ℕ) (C : MonotoneRealCircuit 2 n S), ¬ Separates C U V := by
  rw [← not_iff_not]
  simpa only [minMonotoneRealCircuitSize, not_forall, not_not] using
    (ENat.iInf_subtype_natCast_ne_top_iff
      (P := fun S => ∃ C : MonotoneRealCircuit 2 n S, Separates C U V) (d := fun S => S))

/-- Whenever `minMonotoneRealCircuitSize U V ≠ ⊤`, the minimum size is attained by a separating
circuit of size `(minMonotoneRealCircuitSize U V).toNat`. -/
theorem exists_separating_circuit_minSize {n : ℕ} {U V : Finset (Finset (Fin n))}
    (hfin : minMonotoneRealCircuitSize U V ≠ ⊤) :
    ∃ C : MonotoneRealCircuit 2 n (minMonotoneRealCircuitSize U V).toNat, Separates C U V := by
  obtain ⟨S, hS, hmin⟩ := ENat.exists_eq_iInf_subtype_natCast (d := fun S => S)
    ((ENat.iInf_subtype_natCast_ne_top_iff (d := fun S => S)).1 hfin)
  change (S : ℕ∞) = minMonotoneRealCircuitSize U V at hmin
  rwa [← hmin, ENat.toNat_natCast]

/-- Minimum size in `ℕ∞` of a Triangle-DAG covering `U × V`, or `⊤` when no such Triangle-DAG
exists. -/
@[expose] noncomputable def minTriangleDAGSize {n : ℕ}
    (U V : Finset (Finset (Fin n))) : ℕ∞ :=
  ⨅ S : { S : ℕ // Nonempty (TriangleDAG n S U V) }, (S.val : ℕ∞)

/-- Any Triangle-DAG covering `U × V` upper-bounds `minTriangleDAGSize U V`. -/
theorem minTriangleDAGSize_le {n S : ℕ} {U V : Finset (Finset (Fin n))}
    (T : TriangleDAG n S U V) : minTriangleDAGSize U V ≤ S :=
  ENat.iInf_subtype_natCast_le (d := fun S => S) ⟨T⟩

/-- `minTriangleDAGSize U V = ⊤` iff no Triangle-DAG covers `U × V`. -/
theorem minTriangleDAGSize_eq_top_iff {n : ℕ} {U V : Finset (Finset (Fin n))} :
    minTriangleDAGSize U V = ⊤ ↔ ∀ S : ℕ, IsEmpty (TriangleDAG n S U V) := by
  rw [← not_iff_not]
  simpa only [minTriangleDAGSize, not_forall, not_isEmpty_iff] using
    (ENat.iInf_subtype_natCast_ne_top_iff
      (P := fun S => Nonempty (TriangleDAG n S U V)) (d := fun S => S))

/-- Whenever `minTriangleDAGSize U V ≠ ⊤`, the minimum size is attained by a Triangle-DAG of size
`(minTriangleDAGSize U V).toNat`. -/
theorem nonempty_triangleDAG_minSize {n : ℕ} {U V : Finset (Finset (Fin n))}
    (hfin : minTriangleDAGSize U V ≠ ⊤) :
    Nonempty (TriangleDAG n (minTriangleDAGSize U V).toNat U V) := by
  obtain ⟨S, hS, hmin⟩ := ENat.exists_eq_iInf_subtype_natCast (d := fun S => S)
    ((ENat.iInf_subtype_natCast_ne_top_iff (d := fun S => S)).1 hfin)
  change (S : ℕ∞) = minTriangleDAGSize U V at hmin
  rwa [← hmin, ENat.toNat_natCast]

end Cslib.Circuits.Monotone.RealWPluck
