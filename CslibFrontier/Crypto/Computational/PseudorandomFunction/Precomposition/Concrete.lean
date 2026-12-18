/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Precomposition
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PPT

/-!
# Concrete security of deterministic PRF precomposition

This module gives resource-indexed (`Game.IndistinguishableWithin`) concrete security transfers
and concrete collision / prefix-extension breaks for deterministic PRF precomposition
(`CslibFrontier/Crypto/Computational/PseudorandomFunction/Precomposition.lean`), toward
[BonehShoup2023], Sections 4.6, 6.6, and 6.8.

For positive computational security, the arbitrary-`{Within}` `…_of_reduction_within` helpers are
conditional algebraic reduction steps parameterized by an admissibility hypothesis on
`PRF.reduction` and carry no encoded TM/Word-RAM running-time or `#5285` description-size
certificate (`#4088`, `#5285`, `#5293`). The `Game.WithinQueries` specializations hold
unconditionally in the query-bounded model. Negative breaks use `twoQueryRelationDistinguisher` over
arbitrary `{Within}`.

## Main definitions

* `Cslib.Crypto.twoQueryRelationDistinguisher`: explicit two-query distinguishing attack testing
  whether replies at `(x₀ n, x₁ n)` satisfy `y₁ == ext n y₀`.

## Main results

* `Cslib.Crypto.precompose_injective_indistinguishableWithin_of_reduction_within`,
  `Cslib.Crypto.precompose_injective_indistinguishableWithin_queries`: concrete injective domain
  precomposition transfers (conditional algebraic reduction step and unconditional
  `Game.WithinQueries` step).
* `Cslib.Crypto.toBitwise_indistinguishableWithin_of_reduction_within`,
  `Cslib.Crypto.toBitwise_indistinguishableWithin_queries`: concrete variable-length bitwise PRF
  transfers via `BitString.pad10star` toward [BonehShoup2023], Section 6.8, Theorem 6.10.
* `Cslib.Crypto.isQueryBounded_twoQueryRelationDistinguisher`,
  `Cslib.Crypto.isOraclePPT_twoQueryRelationDistinguisher`,
  `Cslib.Crypto.eval_ideal_twoQueryRelation_apply_true`,
  `Cslib.Crypto.eval_ideal_twoQueryRelation_true_le`,
  `Cslib.Crypto.eval_ideal_twoQueryCollision_true_eq`,
  `Cslib.Crypto.twoQueryRelation_advantage_ge_of_eval_ge`,
  `Cslib.Crypto.twoQueryRelation_advantage_ge`,
  `Cslib.Crypto.advantage_twoQueryCollision_precompose_eq`,
  `Cslib.Crypto.not_precompose_indistinguishableWithin_of_collision`,
  `Cslib.Crypto.not_precompose_indistinguishableWithin_of_extension`: concrete
  `1 - ((2 : ℝ≥0) ^ outLen n)⁻¹` distinguishing breaks and `¬ Game.IndistinguishableWithin`
  refutations over arbitrary `{Within}` when precomposition collides or when `F` admits an
  extension relation.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Sections 4.6, 6.6 (Theorem 6.8), and 6.8 (Theorem 6.10).
-/

public section

namespace Cslib.Crypto

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete `IndistinguishableWithin` transfers -/

/-- Conditional algebraic reduction step for injective deterministic precomposition
(`fun k q => F k (encode k.length q)` under `prfRealGameOn valid` vs `prfIdealGameOn valid`),
parameterized by `hmap` over `{SourceWithin}` and `{TargetWithin}`. This helper is not the cited
[BonehShoup2023], §4.6 / Theorem 6.8 endpoint and carries no encoded TM/Word-RAM running-time or
`#5285` description-size certificate (`#4088`, `#5285`, `#5293`); instantiating
`{SourceWithin}`/`{TargetWithin}` with unbounded-description computational classes does not resolve
asymptotic satisfiability. -/
theorem precompose_injective_indistinguishableWithin_of_reduction_within
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → OracleDistinguisher → Prop}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {valid targetValid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn targetValid F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn targetValid outLen B n)) SourceWithin ε)
    (htarget : ∀ n q, valid n q = true → targetValid n (encode n q) = true)
    (hinj : ∀ n, Set.InjOn (encode n) {q | valid n q = true})
    (mapRes : ℕ → TargetResource → SourceResource)
    (hmap : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r) (PRF.reduction valid encode A)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn valid (fun k q => F k (encode k.length q)) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      TargetWithin (fun n r => ε n (mapRes n r)) := by
  refine (Game.IndistinguishableWithin.of_reduction hF
    (PRF.reduction valid encode) mapRes
    (fun _ _ => 1) (fun _ _ => 0) hmap fun n r A _ => ?_).mono fun _ _ => by simp
  rw [PRF.real_reduction valid targetValid encode F A n (htarget n),
    PRF.ideal_reduction valid targetValid encode outLen A n (hinj n) (htarget n),
    one_mul, add_zero]

/-- Pure query-bounded concrete injective precomposition (`Game.WithinQueries`, without any runtime
assumption). -/
theorem precompose_injective_indistinguishableWithin_queries
    {valid targetValid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool} {ε : ℕ → ℕ → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval (prfRealGameOn targetValid F B n))
      (fun B n => ProbComp.eval (prfIdealGameOn targetValid outLen B n)) Game.WithinQueries ε)
    (htarget : ∀ n q, valid n q = true → targetValid n (encode n q) = true)
    (hinj : ∀ n, Set.InjOn (encode n) {q | valid n q = true}) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn valid (fun k q => F k (encode k.length q)) A n))
      (fun A n => ProbComp.eval (prfIdealGameOn valid outLen A n))
      Game.WithinQueries ε :=
  precompose_injective_indistinguishableWithin_of_reduction_within hF htarget hinj
    (fun _ q => q) fun _ _ A hq => PRF.isQueryBounded_reduction valid encode A hq

/-- Conditional algebraic reduction step for `toBitwise` precomposition via `BitString.pad10star`
(`boundedBitWordValid blockWidth maxBlocks` from `nonemptyBlockWordValid`), parameterized by `hmap`
over `{SourceWithin}` and `{TargetWithin}`. This helper is not the cited [BonehShoup2023], §6.8,
Theorem 6.10 endpoint and carries no encoded TM/Word-RAM running-time or `#5285` description-size
certificate (`#4088`, `#5285`, `#5293`); instantiating `{SourceWithin}`/`{TargetWithin}` with
unbounded-description computational classes does not resolve asymptotic satisfiability. -/
theorem toBitwise_indistinguishableWithin_of_reduction_within
    {SourceResource TargetResource : Type*}
    {SourceWithin : ℕ → SourceResource → OracleDistinguisher → Prop}
    {TargetWithin : ℕ → TargetResource → OracleDistinguisher → Prop}
    {blockWidth maxBlocks outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    {ε : ℕ → SourceResource → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval
        (prfRealGameOn (PRF.nonemptyBlockWordValid blockWidth fun m => maxBlocks m + 1) F B n))
      (fun B n => ProbComp.eval
        (prfIdealGameOn
          (PRF.nonemptyBlockWordValid blockWidth fun m => maxBlocks m + 1) outLen B n))
      SourceWithin ε)
    (mapRes : ℕ → TargetResource → SourceResource)
    (hmap : ∀ n r A, TargetWithin n r A →
      SourceWithin n (mapRes n r)
        (PRF.reduction (PRF.boundedBitWordValid blockWidth maxBlocks)
          (fun m => BitString.pad10star (blockWidth m)) A)) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn (PRF.boundedBitWordValid blockWidth maxBlocks)
          (fun k q => F k (BitString.pad10star (blockWidth k.length) q)) A n))
      (fun A n => ProbComp.eval
        (prfIdealGameOn (PRF.boundedBitWordValid blockWidth maxBlocks) outLen A n))
      TargetWithin (fun n r => ε n (mapRes n r)) :=
  precompose_injective_indistinguishableWithin_of_reduction_within hF
    (fun _ _ hq => PRF.nonemptyBlockWordValid_pad10star hq)
    (fun n _ _ _ _ h => BitString.pad10star_injective (blockWidth n) h) mapRes hmap

/-- Pure query-bounded `toBitwise` transfer (`Game.WithinQueries`). -/
theorem toBitwise_indistinguishableWithin_queries
    {blockWidth maxBlocks outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    {ε : ℕ → ℕ → ℝ≥0}
    (hF : Game.IndistinguishableWithin
      (fun B n => ProbComp.eval
        (prfRealGameOn (PRF.nonemptyBlockWordValid blockWidth fun m => maxBlocks m + 1) F B n))
      (fun B n => ProbComp.eval
        (prfIdealGameOn
          (PRF.nonemptyBlockWordValid blockWidth fun m => maxBlocks m + 1) outLen B n))
      Game.WithinQueries ε) :
    Game.IndistinguishableWithin
      (fun A n => ProbComp.eval
        (prfRealGameOn (PRF.boundedBitWordValid blockWidth maxBlocks)
          (fun k q => F k (BitString.pad10star (blockWidth k.length) q)) A n))
      (fun A n => ProbComp.eval
        (prfIdealGameOn (PRF.boundedBitWordValid blockWidth maxBlocks) outLen A n))
      Game.WithinQueries ε :=
  toBitwise_indistinguishableWithin_of_reduction_within hF (fun _ q => q) fun _ _ A hq =>
    PRF.isQueryBounded_reduction _ _ A hq

/-! ### Explicit two-query collision and extension breaks -/

/-- Explicit two-query distinguisher: queries `x₀ n` and `x₁ n`, truncating both replies to
`outLen n` bits, and outputs `y₁ == ext n y₀`. Taking `ext := fun _ y => y` gives an equality
collision distinguisher. -/
@[expose] def twoQueryRelationDistinguisher (outLen : ℕ → ℕ)
    (x₀ x₁ : ℕ → List Bool) (ext : ℕ → List Bool → List Bool) : OracleDistinguisher :=
  fun n _ => do
    let y₀ ← List.take (outLen n) <$> ProbOracleComp.query ((), x₀ n)
    let y₁ ← List.take (outLen n) <$> ProbOracleComp.query ((), x₁ n)
    return (y₁ == ext n y₀)

/-- `twoQueryRelationDistinguisher` always makes at most `2` oracle queries. -/
theorem isQueryBounded_twoQueryRelationDistinguisher (outLen : ℕ → ℕ)
    (x₀ x₁ : ℕ → List Bool) (ext : ℕ → List Bool → List Bool) (n : ℕ) (aux : List Bool) :
    (twoQueryRelationDistinguisher outLen x₀ x₁ ext n aux).IsQueryBounded 2 := by
  have h1 : ∀ _y₀ : List Bool, (List.take (outLen n) <$>
      ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
        ((), x₁ n)).IsQueryBounded 1 :=
    fun _ => (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  refine (((OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.query (spec := fun _ : Unit × List Bool => List Bool)
      ((), x₀ n))).bind fun y₀ => (h1 y₀).bind fun _ => .pure _ 0).mono (by decide)

/-- Polynomial-time bounds on `outLen`, `x₀`, `x₁`, and `ext` certify
`twoQueryRelationDistinguisher` as uniform strict `IsOraclePPT`. -/
theorem isOraclePPT_twoQueryRelationDistinguisher {outLen : ℕ → ℕ}
    {x₀ x₁ : ℕ → List Bool} {ext : ℕ → List Bool → List Bool}
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hx₀ : ComputableInPolyTime x₀ encUnary encBits)
    (hx₁ : ComputableInPolyTime x₁ encUnary encBits)
    (hext : ComputableInPolyTime (fun p : ℕ × List Bool => ext p.1 p.2)
      (encProd encUnary encBits) encBits) :
    IsOraclePPT (Operation := Unit) encBool (twoQueryRelationDistinguisher outLen x₀ x₁ ext) := by
  refine IsOraclePPTOn.isOraclePPT ?_
  change IsOraclePPTOn (encProd encUnary encBits) encBool
    (fun p : ℕ × List Bool => do
      let y₀ ← List.take (outLen p.1) <$> ProbOracleComp.query ((), x₀ p.1)
      let y₁ ← List.take (outLen p.1) <$> ProbOracleComp.query ((), x₁ p.1)
      return (y₁ == ext p.1 y₀))
  ppt

/-- On any two distinct valid queries `(x₀ n, x₁ n)`, `twoQueryRelationDistinguisher` in the
ideal PRF game reduces to sampling `y₀, y₁` independently and uniformly from `outLen n` bits and
testing `y₁ == ext n y₀`. -/
theorem eval_ideal_twoQueryRelation_apply_true
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ} {x₀ x₁ : ℕ → List Bool}
    {ext : ℕ → List Bool → List Bool} {n : ℕ}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n) :
    ProbComp.eval
        (prfIdealGameOn valid outLen (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n) true =
      (BitString.uniformList (outLen n)).bind
        (fun y₀ => (BitString.uniformList (outLen n)).map fun y₁ => y₁ == ext n y₀) true := by
  simp only [prfIdealGameOn, twoQueryRelationDistinguisher, ProbComp.eval_map,
    ProbOracleComp.eval_run_interpret_eq_runWith]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, cachedRandomFunctionOracle, cachedSamplerOracle, hv₀, hv₁,
    memoize, List.lookup_nil, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, pmf_norm, Function.comp_def, Prod.map_apply, id_eq, List.lookup_cons,
    beq_eq_false_iff_ne.mpr hne.symm]
  refine congrArg (· true) (Probability.PMF.bind_congr_on_support _ _ _ fun y₀ hy₀ =>
    PMF.map_congr_on_support _ _ _ fun y₁ hy₁ => ?_)
  rw [List.take_of_length_le (BitString.length_of_mem_support_uniformList hy₀).le,
    List.take_of_length_le (BitString.length_of_mem_support_uniformList hy₁).le]

/-- In the ideal PRF game, `twoQueryRelationDistinguisher` accepts with probability at most
`2 ^ (-(outLen n))` on any two distinct queries where `x₁ n` is valid. -/
theorem eval_ideal_twoQueryRelation_true_le
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ} {x₀ x₁ : ℕ → List Bool}
    {ext : ℕ → List Bool → List Bool} {n : ℕ}
    (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n) :
    ProbComp.eval
        (prfIdealGameOn valid outLen (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n) true ≤
      ((2 : ℝ≥0∞) ^ outLen n)⁻¹ := by
  by_cases hv₀ : valid n (x₀ n) = true
  · rw [eval_ideal_twoQueryRelation_apply_true hv₀ hv₁ hne, PMF.bind_apply]
    calc ∑' y₀ : List Bool, BitString.uniformList (outLen n) y₀ *
          ((BitString.uniformList (outLen n)).map fun y₁ => y₁ == ext n y₀) true
        = ∑' y₀ : List Bool, BitString.uniformList (outLen n) y₀ *
            BitString.uniformList (outLen n) (ext n y₀) := by
          refine tsum_congr fun y₀ => congrArg _ ?_
          rw [PMF.map_apply, tsum_eq_single (ext n y₀) fun y hy => by simp [hy]]
          simp
      _ ≤ ∑' y₀ : List Bool, BitString.uniformList (outLen n) y₀ * ((2 : ℝ≥0∞) ^ outLen n)⁻¹ :=
          tsum_le_tsum fun y₀ => mul_le_mul_right (by
            simpa only [one_div] using BitString.uniformList_apply_le (outLen n) (ext n y₀)) _
      _ = ((2 : ℝ≥0∞) ^ outLen n)⁻¹ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · have hv₀f : valid n (x₀ n) = false := Bool.eq_false_iff.mpr hv₀
    have hid :
        ProbComp.eval
            (prfIdealGameOn valid outLen (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n) true =
          ((BitString.uniformList (outLen n)).map fun y₁ => y₁ == ext n []) true := by
      simp only [prfIdealGameOn, twoQueryRelationDistinguisher, ProbComp.eval_map,
        ProbOracleComp.eval_run_interpret_eq_runWith]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, cachedRandomFunctionOracle,
        cachedSamplerOracle, hv₀f, hv₁, Bool.false_eq_true, ↓reduceIte, memoize, List.lookup_nil,
        ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, pmf_norm,
        Function.comp_def, Prod.map_apply, id_eq, List.take_nil]
      refine congrArg (· true) (PMF.map_congr_on_support _ _ _ fun y₁ hy₁ => ?_)
      rw [List.take_of_length_le (BitString.length_of_mem_support_uniformList hy₁).le]
    rw [hid, PMF.map_apply, tsum_eq_single (ext n []) fun y hy => by simp [hy]]
    simpa only [beq_self_eq_true, ↓reduceIte, one_div] using
      BitString.uniformList_apply_le (outLen n) (ext n [])

/-- In the ideal PRF game, `twoQueryRelationDistinguisher` with any length-preserving relation
`ext` accepts with probability exactly `2 ^ (-(outLen n))` on any two distinct valid queries. -/
theorem eval_ideal_twoQueryRelation_true_eq
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ} {x₀ x₁ : ℕ → List Bool}
    {ext : ℕ → List Bool → List Bool} {n : ℕ}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n)
    (hext : ∀ y, y.length = outLen n → (ext n y).length = outLen n) :
    ProbComp.eval (prfIdealGameOn valid outLen
        (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n) true =
      ((2 : ℝ≥0∞) ^ outLen n)⁻¹ := by
  rw [eval_ideal_twoQueryRelation_apply_true hv₀ hv₁ hne, PMF.bind_apply]
  have hterm (y₀ : List Bool) :
      BitString.uniformList (outLen n) y₀ *
          ((BitString.uniformList (outLen n)).map fun y₁ => y₁ == ext n y₀) true =
        BitString.uniformList (outLen n) y₀ * ((2 : ℝ≥0∞) ^ outLen n)⁻¹ := by
    by_cases hy₀ : y₀ ∈ (BitString.uniformList (outLen n)).support
    · have hl := hext y₀ (BitString.length_of_mem_support_uniformList hy₀)
      rw [PMF.map_apply, tsum_eq_single (ext n y₀) fun y hy => by simp [hy]]
      simp [hl, BitString.uniformList_apply]
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hy₀, zero_mul, zero_mul]
  simp_rw [hterm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- In the ideal PRF game, `twoQueryRelationDistinguisher` with equality relation
`ext := fun _ y => y` accepts with probability exactly `2 ^ (-(outLen n))` on any two distinct
valid queries. -/
theorem eval_ideal_twoQueryCollision_true_eq
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ} {x₀ x₁ : ℕ → List Bool} {n : ℕ}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n) :
    ProbComp.eval (prfIdealGameOn valid outLen
        (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)) n) true =
      ((2 : ℝ≥0∞) ^ outLen n)⁻¹ :=
  eval_ideal_twoQueryRelation_true_eq hv₀ hv₁ hne fun _ h => h

private theorem eval_real_twoQueryRelation_true_eq
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ} {G : List Bool → List Bool → List Bool}
    {x₀ x₁ : ℕ → List Bool} {ext : ℕ → List Bool → List Bool} {n : ℕ}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true)
    (hrel : ∀ k, k.length = n →
      (G k (x₁ n)).take (outLen n) = ext n ((G k (x₀ n)).take (outLen n))) :
    ProbComp.eval
        (prfRealGameOn valid G (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n) true = 1 := by
  simp only [prfRealGameOn, twoQueryRelationDistinguisher, ProbComp.eval_bind,
    ProbOracleComp.eval_run, prfOracleOn, BitString.eval_sampleList, PMF.bind_apply,
    OracleComp.interpret_bind, OracleComp.interpret_map, OracleComp.interpret_pure]
  calc ∑' k, BitString.uniformList n k * _
      = ∑' k, BitString.uniformList n k := tsum_congr fun k => by
        by_cases hk : k ∈ (BitString.uniformList n).support
        · have hklen := BitString.length_of_mem_support_uniformList hk
          simp [hv₀, hv₁, hrel k hklen]
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hk, zero_mul]
    _ = 1 := PMF.tsum_coe _

/-- Any real PRF-like game `realGame` accepting `twoQueryRelationDistinguisher outLen x₀ x₁ ext`
with probability at least `p` on distinct queries `(x₀ n, x₁ n)` where `x₁ n` is valid achieves
distinguishing advantage at least `p - ((2 : ℝ≥0) ^ outLen n)⁻¹` against
`prfIdealGameOn valid outLen`. -/
theorem twoQueryRelation_advantage_ge_of_eval_ge
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ}
    {realGame : OracleDistinguisher → ℕ → ProbComp Bool}
    {x₀ x₁ : ℕ → List Bool} {ext : ℕ → List Bool → List Bool} {p : ℝ≥0} {n : ℕ}
    (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n)
    (hreal : (p : ℝ≥0∞) ≤
      ProbComp.eval (realGame (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n) true) :
    p - ((2 : ℝ≥0) ^ outLen n)⁻¹ ≤
      Game.advantage
        (ProbComp.eval (realGame (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n))
        (ProbComp.eval (prfIdealGameOn valid outLen
          (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n)) := by
  have hreal_nn : p ≤ Game.succProbability
      (ProbComp.eval (realGame (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n)) := by
    rw [Game.succProbability, ← ENNReal.coe_le_coe,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    exact hreal
  have hideal_nn : Game.succProbability (ProbComp.eval (prfIdealGameOn valid outLen
      (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n)) ≤ ((2 : ℝ≥0) ^ outLen n)⁻¹ := by
    rw [Game.succProbability, ← ENNReal.coe_le_coe,
      ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
    simpa using eval_ideal_twoQueryRelation_true_le hv₁ hne
  rw [← NNReal.coe_le_coe, Game.coe_advantage, NNReal.coe_sub_def]
  have hr : (p : ℝ) ≤ Game.succProbability
      (ProbComp.eval (realGame (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n)) := hreal_nn
  have hi : (Game.succProbability (ProbComp.eval (prfIdealGameOn valid outLen
      (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n)) : ℝ) ≤
      (((2 : ℝ≥0) ^ outLen n)⁻¹ : ℝ≥0) := hideal_nn
  exact max_le (le_trans (by linarith) (le_abs_self _)) (abs_nonneg _)

/-- If `y₁ = ext n y₀` holds identically on `prfRealGameOn valid G` at distinct valid inputs
`(x₀ n, x₁ n)`, then `twoQueryRelationDistinguisher` achieves concrete distinguishing advantage at
least `1 - ((2 : ℝ≥0) ^ outLen n)⁻¹` (`≥ 1 / 2` whenever `1 ≤ outLen n`). -/
theorem twoQueryRelation_advantage_ge
    {valid : ℕ → List Bool → Bool} {outLen : ℕ → ℕ} {G : List Bool → List Bool → List Bool}
    {x₀ x₁ : ℕ → List Bool} {ext : ℕ → List Bool → List Bool} {n : ℕ}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n)
    (hlen : ∀ k, k.length = n → (G k (x₀ n)).length ≤ outLen n ∧ (G k (x₁ n)).length ≤ outLen n)
    (hrel : ∀ k, k.length = n → G k (x₁ n) = ext n (G k (x₀ n))) :
    1 - ((2 : ℝ≥0) ^ outLen n)⁻¹ ≤
      Game.advantage
        (ProbComp.eval (prfRealGameOn valid G (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n))
        (ProbComp.eval (prfIdealGameOn valid outLen
          (twoQueryRelationDistinguisher outLen x₀ x₁ ext) n)) :=
  twoQueryRelation_advantage_ge_of_eval_ge hv₁ hne (by
    rw [eval_real_twoQueryRelation_true_eq hv₀ hv₁ fun k hk => by
      rw [List.take_of_length_le (hlen k hk).1, List.take_of_length_le (hlen k hk).2,
        hrel k hk]]
    simp)

/-- Exact concrete collision break (`1 - ((2 : ℝ≥0) ^ outLen n)⁻¹`) when precomposition loses
injectivity (`encode n (x₀ n) = encode n (x₁ n)` for distinct valid `x₀ n ≠ x₁ n`). -/
theorem advantage_twoQueryCollision_precompose_eq
    {valid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool} {outLen : ℕ → ℕ}
    {F : List Bool → List Bool → List Bool} {x₀ x₁ : ℕ → List Bool} {n : ℕ}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n)
    (hcoll : encode n (x₀ n) = encode n (x₁ n)) :
    Game.advantage
        (ProbComp.eval (prfRealGameOn valid (fun k q => F k (encode k.length q))
          (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)) n))
        (ProbComp.eval (prfIdealGameOn valid outLen
          (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)) n)) =
      1 - ((2 : ℝ≥0) ^ outLen n)⁻¹ := by
  have hreal_nn : Game.succProbability (ProbComp.eval (prfRealGameOn valid
      (fun k q => F k (encode k.length q))
      (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)) n)) = 1 := by
    rw [Game.succProbability, eval_real_twoQueryRelation_true_eq hv₀ hv₁
      (fun k hk => by simp only [hk, hcoll])]
    rfl
  have hideal_nn : Game.succProbability (ProbComp.eval (prfIdealGameOn valid outLen
      (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)) n)) =
      ((2 : ℝ≥0) ^ outLen n)⁻¹ := by
    rw [Game.succProbability, eval_ideal_twoQueryCollision_true_eq hv₀ hv₁ hne]
    simp [ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
  rw [← NNReal.coe_inj, Game.coe_advantage, hreal_nn, hideal_nn, NNReal.coe_sub_def,
    abs_of_nonneg (sub_nonneg.mpr (by
      exact_mod_cast inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)))),
    max_eq_left (sub_nonneg.mpr (by
      exact_mod_cast inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2))))]

/-- **Non-injective precomposition refutes `Game.IndistinguishableWithin`** over any arbitrary
resource class `Within` containing the `2`-query collision distinguisher whenever `ε n r` lies
below `1 - ((2 : ℝ≥0) ^ outLen n)⁻¹` (in particular whenever `1 ≤ outLen n` and `ε n r < 1/2`). -/
theorem not_precompose_indistinguishableWithin_of_collision
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {valid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    {ε : ℕ → Resource → ℝ≥0} {x₀ x₁ : ℕ → List Bool} {n : ℕ} {r : Resource}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n)
    (hcoll : encode n (x₀ n) = encode n (x₁ n))
    (hw : Within n r (twoQueryRelationDistinguisher outLen x₀ x₁ (fun _ y => y)))
    (hlt : ε n r < 1 - ((2 : ℝ≥0) ^ outLen n)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (prfRealGameOn valid (fun k q => F k (encode k.length q)) A m))
        (fun A m => ProbComp.eval (prfIdealGameOn valid outLen A m)) Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hw (by
    rw [advantage_twoQueryCollision_precompose_eq hv₀ hv₁ hne hcoll]
    exact hlt)

/-- **Prefix/relation-extension break refutes `Game.IndistinguishableWithin`** over any arbitrary
resource class `Within` containing the `2`-query extension distinguisher whenever `F k (encode ...)`
satisfies `ext n` between two distinct valid inputs and `ε n r < 1 - ((2 : ℝ≥0) ^ outLen n)⁻¹`. -/
theorem not_precompose_indistinguishableWithin_of_extension
    {Resource : Type*} {Within : ℕ → Resource → OracleDistinguisher → Prop}
    {valid : ℕ → List Bool → Bool} {encode : ℕ → List Bool → List Bool}
    {outLen : ℕ → ℕ} {F : List Bool → List Bool → List Bool}
    {ε : ℕ → Resource → ℝ≥0} {x₀ x₁ : ℕ → List Bool} {ext : ℕ → List Bool → List Bool}
    {n : ℕ} {r : Resource}
    (hv₀ : valid n (x₀ n) = true) (hv₁ : valid n (x₁ n) = true) (hne : x₀ n ≠ x₁ n)
    (hlen : ∀ k, k.length = n →
      (F k (encode n (x₀ n))).length ≤ outLen n ∧ (F k (encode n (x₁ n))).length ≤ outLen n)
    (hext : ∀ k, k.length = n → F k (encode n (x₁ n)) = ext n (F k (encode n (x₀ n))))
    (hw : Within n r (twoQueryRelationDistinguisher outLen x₀ x₁ ext))
    (hlt : ε n r < 1 - ((2 : ℝ≥0) ^ outLen n)⁻¹) :
    ¬ Game.IndistinguishableWithin
        (fun A m => ProbComp.eval (prfRealGameOn valid (fun k q => F k (encode k.length q)) A m))
        (fun A m => ProbComp.eval (prfIdealGameOn valid outLen A m)) Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hw (lt_of_lt_of_le hlt
    (twoQueryRelation_advantage_ge (valid := valid) (outLen := outLen)
      (G := fun k q => F k (encode k.length q)) (x₀ := x₀) (x₁ := x₁) (ext := ext)
      hv₀ hv₁ hne (fun k hk => by simpa only [hk] using hlen k hk)
      (fun k hk => by simpa only [hk] using hext k hk)))

end Cslib.Crypto
