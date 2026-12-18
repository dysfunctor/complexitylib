/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.BooleanAnalysis.BoundedIncidenceSemantics.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.PolyTime.BooleanAnalysis.SparsePolyCounter.Branching
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialQueries
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Native Step and Measurement-Payload Certificates for Bounded-Incidence Branch Evaluation

This file establishes polynomial-time stage certificates and uniform `ComputableInOWithOutput` /
`PolyBounded`-workspace bounds for the inner group-cube and two-pass measurement-fiber payload
evaluators of the bounded-incidence $\mathbb{F}_2$ polynomial-system branch algorithm of
[OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH] (§3.3, Lemma 3.2, p. 23;
§§5.3–5.4, Proposition 5.3, pp. 37–38; Appendix B.2–B.3, pp. 48–50).

Specifically, we define explicit bit-list encodings for the closed stage contexts `GroupEvalCtx`,
`MeasStepCtx`, and `SubsetStepCtx`, certify `validBranchEvalParams`, `validDesignShape`, and
`evalGroupFactorJet` in polynomial time, and compose `BooleanMeasurements.searchCertificate`
(Pass 1) with `CommonCountingAccum.computableInO_streamGroupJetSum` and
`CommonCountingAccum.computableInPolyTime_prodJet` (Pass 2) across the $r_u$ variable groups to
certify the per-measurement-word payload `evalMeasPayload` in
$O\bigl((r_u (2^{d_{\max}} + 1) + 1) \cdot \operatorname{poly}(|\mathrm{input}|)\bigr)$ time and
globally polynomial workspace.

## Main definitions

* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.encGroupEvalCtx`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.encMeasStepCtx`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.encSubsetStepCtx`: bit-list encodings for
  the closed step contexts of `CommonCountingAccum.streamGroupJetSum`, `MeasurementFold.run`, and
  `SubsetPairFold.run`.
* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.maxGroupDim`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.maxAllGroupDim`: unary-clamped maximum
  variable-group dimensions at a single interpolation node and across all $Q_u$ nodes.
* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.evalMeasPayload`: standalone two-pass
  measurement-word payload returning `some prodJet` when all $r_u$ group fibers are nonempty and
  `none` otherwise.

## Main results

* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.computableInPolyTime_validBranchEvalParams`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.computableInPolyTime_validDesignShape`,
  `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.computableInPolyTime_evalGroupFactorJet`:
  polynomial-time certificates for the entry guard, design-shape guard, and restricted local-cube
  group factor-jet summand.
* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.measurementStepBody_eq`: decomposition of
  `measurementStepBody` through `evalMeasPayload` and `Option.elim`.
* `Cslib.Complexity.SubexponentialSAT.SparsePolyCounter.exists_computableInO_measPayload`: uniform
  `ComputableInOWithOutput` time and `PolyBounded` workspace bound for `evalMeasPayload`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §3.3 (Lemma 3.2, p. 23),
  §§5.3–5.4 (Proposition 5.3, pp. 37–38), and Appendix B.2–B.3 (pp. 48–50).
-/

public section

namespace Cslib.Complexity.SubexponentialSAT.SparsePolyCounter

open Finset Cslib Cslib.BitString Cslib.CommonCountingAccum Cslib.Complexity Cslib.GenericRAM
open Cslib.LinearAlgebra Turing.MultiTapeTM

/-! ### 1. Stage Encodings and Polynomial-Time Step Helpers -/

section StageHelpers

open ComputableInPolyTime

/-- Bit-list encoding of a precollected `(eq, rowsCoeffs)` pair: the equation's monomial lists
(binary variable indices) framed before its nested signed-binary replacement-row table. -/
abbrev encGroupEqEntry : (List (List ℕ) × List (List (List ℤ))) ↪ List Bool :=
  encProd (encList (encList encNat)) (encList (encList (encList encIntBin)))

/-- Bit-list encoding of `StageDims`: `(numVars, numGroups, measRows)` in unary. -/
enc_structure encStageDims : StageDims where
  numVars : encUnary, numGroups : encUnary, measRows : encUnary

/-- Bit-list encoding of `MeasFoldBounds`: `measCount` in unary, `entryCap` in binary. -/
enc_structure encMeasFoldBounds : MeasFoldBounds where
  measCount : encUnary, entryCap : encNat

/-- Bit-list encoding of `JetDims`: `(jetOrder, precision, maxDegree)` in unary. -/
enc_structure encJetDims : JetDims where
  jetOrder : encUnary, precision : encUnary, maxDegree : encUnary

/-- Bit-list encoding of `GroupEvalDims`: `(numVars, jetOrder, precision, maxDegree)` in unary. -/
enc_structure encGroupEvalDims : GroupEvalDims where
  numVars : encUnary, jetOrder : encUnary, precision : encUnary, maxDegree : encUnary

/-- Bit-list encoding of `NodeScale`: `(node, denom)` in signed binary. -/
enc_structure encNodeScale : NodeScale where
  node : encIntBin, denom : encIntBin

/-- Bit-list encoding of `GroupMeasData`: binary variable-index list, signed-binary measurement
matrix, and signed-binary target measurement slice. -/
enc_structure encGroupMeasData : GroupMeasData where
  varGroup : (encList encNat), measMatrix : (encList (encList encIntBin)),
  targetMeas : (encList encIntBin)

/-- Bit-list encoding of `NodeGroupTables`: per-group binary variable-index lists framed before
per-group signed-binary measurement matrices. -/
enc_structure encNodeGroupTables : NodeGroupTables where
  varGroups : (encList (encList encNat)),
  groupMeasMatrices : (encList (encList (encList encIntBin)))

/-- Bit-list encoding of `SubsetMasks`: `(indE, indU)` via `encBits`. -/
enc_structure encSubsetMasks : SubsetMasks where
  indE : encBits, indU : encBits

/-- Bit-list encoding of `GroupEvalMasks`: `(indE, indU, baseAssignment)` via `encBits`. -/
enc_structure encGroupEvalMasks : GroupEvalMasks where
  indE : encBits, indU : encBits, baseAssignment : encBits

/-- Bit-list encoding for `GroupEvalCtx`, encoding `(n', J, ℓ, k')` in unary, `(node, denom)` and
measurement vectors in signed binary, bit masks via `encBits`, and precollected group equations with
replacement-row tables as nested lists, preserving the grouped wire layout. -/
enc_structure encGroupEvalCtx : GroupEvalCtx where
  toGroupEvalDims : encGroupEvalDims,
  toNodeScale : encNodeScale,
  toGroupMeasData : encGroupMeasData,
  toGroupEvalMasks : encGroupEvalMasks,
  groupEqs : (encList encGroupEqEntry)

/-- Bit-list encoding for `MeasStepCtx`, encoding `(n', r_u, m_rows)` and `(J, ℓ, k')` in unary
together with node parameters, per-group variable/measurement slices, subset bit masks, and
precollected group equations, preserving the grouped wire layout. -/
enc_structure encMeasStepCtx : MeasStepCtx where
  toStageDims : encStageDims,
  toJetDims : encJetDims,
  toNodeScale : encNodeScale,
  toNodeGroupTables : encNodeGroupTables,
  toSubsetMasks : encSubsetMasks,
  groupEqLists : (encList (encList encGroupEqEntry))

/-- Bit-list encoding for `SubsetStepCtx`, encoding `(n', r_u, m_rows)` and `(J, ℓ, k')` in unary,
`(c_meas, D_cap)` as `(encUnary, encNat)`, and the fixed per-node group and equation tables,
preserving the grouped wire layout. -/
enc_structure encSubsetStepCtx : SubsetStepCtx where
  toStageDims : encStageDims,
  toMeasFoldBounds : encMeasFoldBounds,
  toJetDims : encJetDims,
  toNodeScale : encNodeScale,
  toNodeGroupTables : encNodeGroupTables,
  groupEqLists : (encList (encList encGroupEqEntry))

@[local fun_prop]
private theorem bi_listGetElem?_nat_dyn {α : Type} {encIn : α ↪ List Bool}
    {xs : α → List ℕ} {idx fallback : α → ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hidx : ComputableInPolyTime idx encIn encUnary)
    (hfb : ComputableInPolyTime fallback encIn encNat) :
    ComputableInPolyTime (fun x => (xs x)[idx x]?.getD (fallback x)) encIn encNat :=
  (ComputableInPolyTime.getElem? hxs hidx).optionGetDWithInput hfb

/-- `validBranchEvalParams` is computable in polynomial time on `encBranchEvalInput`. -/
theorem computableInPolyTime_validBranchEvalParams :
    ComputableInPolyTime validBranchEvalParams encBranchEvalInput encBool := by
  unfold validBranchEvalParams
  repeat apply bool_and'
  all_goals first
    | polytime
    | exact binary_le' (by fun_prop) (unary_to_binary.comp (by polytime))

/-- `validDesignShape` is computable in polynomial time when `(n', r_u, m_eq)` are given in unary
and `data` is encoded via `encReplacementDesignData`. -/
theorem computableInPolyTime_validDesignShape {α : Type} {encIn : α ↪ List Bool}
    {n' r_u m_eq : α → ℕ} {data : α → ReplacementDesignData}
    (hn' : ComputableInPolyTime n' encIn encUnary)
    (hru : ComputableInPolyTime r_u encIn encUnary)
    (hmeq : ComputableInPolyTime m_eq encIn encUnary)
    (hdata : ComputableInPolyTime data encIn encReplacementDesignData) :
    ComputableInPolyTime (fun x => validDesignShape (n' x) (r_u x) (m_eq x) (data x))
      encIn encBool := by
  polytime [validDesignShape]

private theorem length_applyGroupBits (n' : ℕ) (Vg : List ℕ) (ug base : List Bool) :
    (applyGroupBits n' Vg ug base).length = n' := by
  simp only [applyGroupBits, List.length_map, List.length_range]

/-- Parameters `(numVars, pos, varGroup, groupBits)` for `applyGroupBits` coordinate scans. -/
private structure ApplyGroupPar where
  /-- Ambient variable count `n'`. -/
  numVars : ℕ
  /-- Target coordinate index `i`. -/
  pos : ℕ
  /-- Variable indices belonging to the group `V_g`. -/
  varGroup : List ℕ
  /-- Group assignment bits `u_g`. -/
  groupBits : List Bool

/-- Right-nested `encProd` layout for `ApplyGroupPar`:
`encProd encNat (encProd encNat (encProd (encList encNat) encBits))` in field order
`(numVars, pos, varGroup, groupBits)`, with `numVars`, `pos`, and `varGroup` entries in binary
(`encNat`) and `groupBits` as raw bits (`encBits`). Bit-for-bit identical to the former private
right-nested `encProd` tuple encoding. -/
private enc_structure encApplyGroupPar : ApplyGroupPar where
  numVars : encNat,
  pos : encNat,
  varGroup : (encList encNat),
  groupBits : encBits

/-- Parameters `(numVars, varGroups, reps)` for `buildBaseAssignment` group folds. -/
private structure BuildBasePar where
  /-- Ambient variable count `n'` (in unary). -/
  numVars : ℕ
  /-- Variable groups `V_{t,g}`. -/
  varGroups : List (List ℕ)
  /-- Group representative assignments. -/
  reps : List (List Bool)

/-- Right-nested `encProd` layout for `BuildBasePar`:
`encProd encUnary (encProd (encList (encList encNat)) (encList encBits))` in field order
`(numVars, varGroups, reps)`, with `numVars` in unary (`encUnary`), `varGroups` entries in binary
(`encNat`), and `reps` as bitstrings (`encBits`). Bit-for-bit identical to the former private
right-nested `encProd` tuple encoding. -/
private enc_structure encBuildBasePar : BuildBasePar where
  numVars : encUnary,
  varGroups : (encList (encList encNat)),
  reps : (encList encBits)

@[local fun_prop]
private theorem computableInPolyTime_applyGroupBits {α : Type} {encIn : α ↪ List Bool}
    {n' : α → ℕ} {Vg : α → List ℕ} {ug base : α → List Bool}
    (hn' : ComputableInPolyTime n' encIn encUnary)
    (hVg : ComputableInPolyTime Vg encIn (encList encNat))
    (hug : ComputableInPolyTime ug encIn encBits)
    (hbase : ComputableInPolyTime base encIn encBits) :
    ComputableInPolyTime (fun x => applyGroupBits (n' x) (Vg x) (ug x) (base x))
      encIn encBits := by
  let e1 := encProd encIn encUnary
  have hpar : ComputableInPolyTime
      (fun p : α × ℕ => ApplyGroupPar.mk (n' p.1) p.2 (Vg p.1) (ug p.1))
      e1 encApplyGroupPar :=
    encApplyGroupPar_mk_polyTime (unary_to_binary.comp' (by polytime))
      (unary_to_binary.comp' (by polytime)) (by polytime) (by polytime)
  have hlist : ComputableInPolyTime (fun p : α × ℕ => List.range (Vg p.1).length)
      e1 (encList encUnary) := by polytime
  have hinit : ComputableInPolyTime (fun p : α × ℕ => (base p.1).getD p.2 false)
      e1 encBool := by polytime
  let stepFn (par : ApplyGroupPar) (cur : Bool) (j : ℕ) : Bool :=
    if par.varGroup.getD j par.numVars == par.pos then par.groupBits.getD j false else cur
  have hstep : ComputableInPolyTime
      (fun q : (ApplyGroupPar × Bool) × ℕ => stepFn q.1.1 q.1.2 q.2)
      (encProd (encProd encApplyGroupPar encBool) encUnary) encBool := by polytime [stepFn]
  have hfold := foldlWith hpar hlist hinit hstep (.const 1)
    (fun _ _ _ => by simp only [encBool_apply, List.length_singleton, le_rfl])
  exact (bits_encList_polyTime encBool).2.comp (mapWithInput (range.comp hn') hfold)

private theorem computableInPolyTime_buildBaseAssignment {α : Type} {encIn : α ↪ List Bool}
    {n' r_u : α → ℕ} {vGroups_t : α → List (List ℕ)} {reps : α → List (List Bool)}
    (hn' : ComputableInPolyTime n' encIn encUnary)
    (hru : ComputableInPolyTime r_u encIn encUnary)
    (hvgs : ComputableInPolyTime vGroups_t encIn (encList (encList encNat)))
    (hreps : ComputableInPolyTime reps encIn (encList encBits)) :
    ComputableInPolyTime (fun x => buildBaseAssignment (n' x) (r_u x) (vGroups_t x) (reps x))
      encIn encBits := by
  have hpar : ComputableInPolyTime
      (fun x => BuildBasePar.mk (n' x) (vGroups_t x) (reps x)) encIn encBuildBasePar := by
    polytime
  have hlist : ComputableInPolyTime (fun x => List.range (r_u x)) encIn (encList encUnary) := by
    polytime
  have hinit : ComputableInPolyTime (fun x => List.replicate (n' x) false) encIn encBits := by
    polytime
  let stepFn (par : BuildBasePar) (acc : List Bool) (g : ℕ) : List Bool :=
    applyGroupBits par.numVars (par.varGroups.getD g []) (par.reps.getD g []) acc
  have hstep : ComputableInPolyTime
      (fun q : (BuildBasePar × List Bool) × ℕ => stepFn q.1.1 q.1.2 q.2)
      (encProd (encProd encBuildBasePar encBits) encUnary) encBits := by polytime [stepFn]
  have hlen_fold (n : ℕ) (vgs : List (List ℕ)) (rps : List (List Bool)) :
      ∀ (xs : List ℕ) (acc : List Bool), acc.length = n →
        (xs.foldl (stepFn ⟨n, vgs, rps⟩) acc).length = n := by
    intro xs; induction xs with
    | nil => exact fun _ h => h
    | cons _ _ ih => intro _ _; exact ih _ (length_applyGroupBits _ _ _ _)
  exact foldlWith hpar hlist hinit hstep hn'.polyBounded fun x _ _ => by
    simp only [encBits_apply]
    exact (hlen_fold (n' x) (vGroups_t x) (reps x) _ _ List.length_replicate).le

@[local fun_prop]
private theorem computableInPolyTime_checkRestrictedGroup {α : Type} {encIn : α ↪ List Bool}
    {n' : α → ℕ} {indE : α → List Bool} {Vg : α → List ℕ} {ug : α → List Bool}
    (hn' : ComputableInPolyTime n' encIn encUnary)
    (hindE : ComputableInPolyTime indE encIn encBits)
    (hVg : ComputableInPolyTime Vg encIn (encList encNat))
    (hug : ComputableInPolyTime ug encIn encBits) :
    ComputableInPolyTime (fun x => checkRestrictedGroup (n' x) (indE x) (Vg x) (ug x))
      encIn encBool := by
  unfold checkRestrictedGroup
  have hgetE : ComputableInPolyTime
      (fun p : α × ℕ => (indE p.1).getD ((Vg p.1).getD p.2 (n' p.1)) false)
      (encProd encIn encUnary) encBool := by
    have hv_cap := binary_min_unary'
      (by polytime : ComputableInPolyTime (fun p : α × ℕ => (indE p.1).length)
        (encProd encIn encUnary) encUnary)
      (bi_listGetElem?_nat_dyn (xs := fun p : α × ℕ => Vg p.1) (idx := Prod.snd)
        (fallback := fun p => n' p.1) (by polytime) (by polytime)
        (unary_to_binary.comp' (by polytime)))
    refine (bitsGetDWithInput (hindE.comp (fst encIn encUnary)) hv_cap false).of_enc_eq fun p => ?_
    congr 1
    dsimp only [Function.comp_apply]
    rw [← List.getD_eq_getElem?_getD]
    by_cases h : (Vg p.1).getD p.2 (n' p.1) < (indE p.1).length
    · rw [Nat.min_eq_right (Nat.le_of_lt h)]
    · rw [Nat.min_eq_left (Nat.le_of_not_lt h), List.getD_eq_default _ _ le_rfl,
        List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
  polytime

/-- `buildEqRowTables` is computable in polynomial time when `n'` is encoded in unary, `eqs'`
via `encSparseSystem`, and `data` via `encReplacementDesignData`. -/
theorem computableInPolyTime_buildEqRowTables {α : Type} {encIn : α ↪ List Bool}
    {n' : α → ℕ} {eqs' : α → List (List (List ℕ))} {data : α → ReplacementDesignData}
    (hn' : ComputableInPolyTime n' encIn encUnary)
    (heqs : ComputableInPolyTime eqs' encIn encSparseSystem)
    (hdata : ComputableInPolyTime data encIn encReplacementDesignData) :
    ComputableInPolyTime (fun x => buildEqRowTables (n' x) (eqs' x) (data x))
      encIn (encList (encList (encList (encList encIntBin)))) := by
  polytime [buildEqRowTables]

/-- `groupEquationsAt` is computable in polynomial time when `(t, g)` are encoded in unary and
the equation, factor-group, and row tables are encoded as nested lists. -/
theorem computableInPolyTime_groupEquationsAt {α : Type} {encIn : α ↪ List Bool}
    {eqs' : α → List (List (List ℕ))} {factorGroups : α → List (List ℕ)}
    {eqRowTables : α → List (List (List (List ℤ)))} {t g : α → ℕ}
    (heqs : ComputableInPolyTime eqs' encIn encSparseSystem)
    (hfg : ComputableInPolyTime factorGroups encIn (encList (encList encNat)))
    (htab : ComputableInPolyTime eqRowTables encIn
      (encList (encList (encList (encList encIntBin)))))
    (ht : ComputableInPolyTime t encIn encUnary)
    (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime
      (fun x => groupEquationsAt (eqs' x) (factorGroups x) (eqRowTables x) (t x) (g x))
      encIn (encList encGroupEqEntry) := by
  have _ : ComputableInPolyTime g encIn encNat := unary_to_binary.comp hg
  polytime [groupEquationsAt]

/-- `evalGroupFactorJet` is computable in polynomial time on
`encProd encGroupEvalCtx (encProd encUnary encBits)`, matching the body-certificate obligation of
`CommonCountingAccum.computableInO_streamGroupJetSum`. -/
theorem computableInPolyTime_evalGroupFactorJet :
    ComputableInPolyTime evalGroupFactorJet
      (encProd encGroupEvalCtx (encProd encUnary encBits)) encIntTable := by
  have hchk2 : ComputableInPolyTime
      (fun p : GroupEvalCtx × (ℕ × List Bool) =>
        decide (BooleanMeasurements.evalBoolMatrix p.1.measMatrix p.2.2 = p.1.targetMeas))
      (encProd encGroupEvalCtx (encProd encUnary encBits)) encBool :=
    (BooleanMeasurements.test_polyTime
      (fst (encList (encList encIntBin)) (encList encIntBin))
      (snd (encList (encList encIntBin)) (encList encIntBin))).comp
      (g := fun p : GroupEvalCtx × (ℕ × List Bool) => ((p.1.measMatrix, p.1.targetMeas), p.2.2))
      (by fun_prop)
  polytime [evalGroupFactorJet]

end StageHelpers

attribute [local fun_prop] computableInPolyTime_buildBaseAssignment

/-! ### 2. Bounded-Range Loop Combinators and Measurement-Payload Certificate -/

section LoopCertificates

open ComputableInPolyTime

/-- Maximum unary-clamped variable-group dimension `min (2 * n') |V_{t,g}|` across `g < r_u` at a
fixed interpolation node `t`. -/
@[expose] def maxGroupDim (n' r_u : ℕ) (vGroups_t : List (List ℕ)) : ℕ :=
  ((List.range r_u).map fun g => min (2 * n') (vGroups_t.getD g []).length).foldl max 0

/-- Maximum unary-clamped variable-group dimension across all nodes `t < Q_u` and groups
`g < r_u`. -/
@[expose] def maxAllGroupDim (n' Q_u r_u : ℕ) (varGroups : List (List (List ℕ))) : ℕ :=
  ((List.range Q_u).map fun t => maxGroupDim n' r_u (varGroups.getD t [])).foldl max 0

/-- The clamped dimension of any group `g < r_u` at a fixed node is bounded by `maxGroupDim`. -/
theorem min_length_le_maxGroupDim {n' r_u g : ℕ} {vGroups_t : List (List ℕ)}
    (hg : g < r_u) :
    min (2 * n') (vGroups_t.getD g []).length ≤ maxGroupDim n' r_u vGroups_t :=
  List.le_max_of_mem
    (l := 0 :: (List.range r_u).map (fun g => min (2 * n') (vGroups_t.getD g []).length))
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g, List.mem_range.mpr hg, rfl⟩))

/-- The node-local maximum clamped group dimension at any node `t < Q_u` is bounded by
`maxAllGroupDim`. -/
theorem maxGroupDim_le_maxAllGroupDim {n' Q_u r_u t : ℕ}
    {varGroups : List (List (List ℕ))} (ht : t < Q_u) :
    maxGroupDim n' r_u (varGroups.getD t []) ≤ maxAllGroupDim n' Q_u r_u varGroups :=
  List.le_max_of_mem
    (l := 0 :: (List.range Q_u).map (fun t => maxGroupDim n' r_u (varGroups.getD t [])))
    (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩))

private theorem absorb_step_add (K P₀ P₁ : ℕ) (hK : 1 ≤ K) :
    K * P₀ + P₁ ≤ K * (P₀ + P₁) := by
  calc K * P₀ + P₁ ≤ K * P₀ + K * P₁ := Nat.add_le_add_left (Nat.le_mul_of_pos_left P₁ hK) _
    _ = K * (P₀ + P₁) := (Nat.mul_add K P₀ P₁).symm

private theorem mapRange_group_bound (r_u G P₀ P₁ : ℕ) :
    (r_u + 1) * ((if r_u = 0 then 0 else (G + 1) * P₀) + P₁) ≤
      (r_u * (G + 1) + 1) * (2 * (P₀ + P₁)) := by
  by_cases hr0 : r_u = 0
  · subst hr0; simp only [↓reduceIte, zero_add, one_mul, Nat.zero_mul]; omega
  · simp only [hr0, ↓reduceIte]
    calc (r_u + 1) * ((G + 1) * P₀ + P₁)
        ≤ (2 * r_u) * ((G + 1) * (P₀ + P₁)) :=
          Nat.mul_le_mul (by omega) (absorb_step_add (G + 1) P₀ P₁ (Nat.succ_pos G))
      _ = (r_u * (G + 1)) * (2 * (P₀ + P₁)) := by ring
      _ ≤ (r_u * (G + 1) + 1) * (2 * (P₀ + P₁)) := Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- **Mapping a per-group computation over the groups.** If the computation at group `g < m x`
runs in `FactorTimePolySpace` with factor bounded by `2 ^ D x + 1`, the map over all `m x` groups
runs in `FactorTimePolySpace` with factor `m x * (2 ^ D x + 1) + 1`. -/
private theorem exists_factorTimePolySpace_groupMap {ι δ : Type} {encIn : ι ↪ List Bool}
    {encB : δ ↪ List Bool} {m D : ι → ℕ} {f : ι × ℕ → δ} {K : ι × ℕ → ℕ}
    {cf : NativeCertificate f (encProd encIn encUnary) encB}
    (hm : ComputableInPolyTime m encIn encUnary)
    (hcf : cf.FactorTimePolySpace K)
    (hK : ∀ x, ∀ g < m x, K (x, g) ≤ 2 ^ D x + 1) :
    ∃ c : NativeCertificate (fun x => (List.range (m x)).map fun g => f (x, g))
        encIn (encList encB),
      c.FactorTimePolySpace (fun x => m x * (2 ^ D x + 1) + 1) := by
  obtain ⟨ov, hov, ht⟩ := hcf.exists_time_polyBounded
  obtain ⟨c, d, hc⟩ := hov.exists_le
  let P (x : ι) : ℕ := c * (2 * (encIn x).length + 2 * m x + 1 + 1) ^ d
  obtain ⟨S, hS, hcomp⟩ :=
    ComputableInOWithOutput.exists_mapRange hm id' hcf.space_polyBounded cf.computes
    (fun x => if m x = 0 then 0 else (2 ^ D x + 1) * P x) fun x g hg => by
      simp only [show m x ≠ 0 by omega, ↓reduceIte]
      have hlen : (encProd encIn encUnary (x, g)).length ≤
          2 * (encIn x).length + 2 * m x + 1 := by
        simp only [length_encProd, encUnary_apply, List.length_replicate]; omega
      exact (ht (x, g)).trans (Nat.mul_le_mul (hK x g hg) ((hc (x, g)).trans
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d))))
  exact ⟨⟨_, S, hcomp⟩, .of_polyBounded
    (by growth_poly : PolyBounded (fun x => (encIn x).length) fun x => 2 * (P x + S x)) hS
    fun x => mapRange_group_bound _ _ _ _⟩

/-- Standalone per-measurement-word two-pass payload: slices `word` across the `r_u` variable
groups, searches each unrestricted group fiber via `BooleanMeasurements.search` (Pass 1), and when
every fiber is nonempty streams restricted local-cube factor-jet sums via
`CommonCountingAccum.streamGroupJetSum` and returns `some (prodJet J ℓ groupJets)` (Pass 2). -/
@[expose] def evalMeasPayload (wc : List ℤ × MeasStepCtx) : Option JetRows :=
  let (word, ctx) := wc
  let repOpts := (List.range ctx.numGroups).map fun g =>
    BooleanMeasurements.search Prod.fst Prod.snd
      ((ctx.groupMeasMatrices.getD g [], (word.drop (g * ctx.measRows)).take ctx.measRows),
        min (2 * ctx.numVars) (ctx.varGroups.getD g []).length)
  if repOpts.all Option.isSome then
    let xStar := buildBaseAssignment ctx.numVars ctx.numGroups ctx.varGroups
      (repOpts.map fun o => o.getD [])
    let groupJets := (List.range ctx.numGroups).map fun g =>
      CommonCountingAccum.streamGroupJetSum evalGroupFactorJet ctx.jetOrder ctx.precision
        (min (2 * ctx.numVars) (ctx.varGroups.getD g []).length)
        { numVars := ctx.numVars, jetOrder := ctx.jetOrder, precision := ctx.precision,
          maxDegree := ctx.maxDegree, toNodeScale := ctx.toNodeScale,
          varGroup := ctx.varGroups.getD g [], measMatrix := ctx.groupMeasMatrices.getD g [],
          targetMeas := (word.drop (g * ctx.measRows)).take ctx.measRows,
          indE := ctx.indE, indU := ctx.indU, baseAssignment := xStar,
          groupEqs := ctx.groupEqLists.getD g [] }
    some (CommonCountingAccum.prodJet ctx.jetOrder ctx.precision groupJets)
  else none

/-- `measurementStepBody` factors into `evalMeasPayload` followed by optional `addJet`
accumulation. -/
theorem measurementStepBody_eq (inp : MeasurementFold.CallbackInput (MeasStepCtx × JetRows)) :
    measurementStepBody inp =
      let (ctx, acc) := inp.acc
      (evalMeasPayload (inp.values, ctx)).elim (ctx, acc)
        (fun y => (ctx, addJet ctx.jetOrder ctx.precision acc y)) := by
  unfold measurementStepBody evalMeasPayload; dsimp only; split_ifs <;> rfl

/-- Measurement-fiber state `(target, ctx, base)` pairing the measurement target vector and step
context with the Pass-1 base assignment `x★`. -/
private structure MeasAssigned where
  /-- Concatenated measurement target word. -/
  target : List ℤ
  /-- Measurement-step stage context. -/
  ctx : MeasStepCtx
  /-- Base assignment constructed from Pass-1 group representatives. -/
  base : List Bool

/-- Right-nested `encProd` layout for `MeasAssigned`:
`encProd (encList encIntBin) (encProd encMeasStepCtx encBits)` in field order
`(target, ctx, base)`, with signed binary integers (`encIntBin`) in `target`, `encMeasStepCtx` for
`ctx`, and raw bits (`encBits`) for `base`. Purely private flattened helper layout; no public
encoded words change. -/
private enc_structure encMeasAssigned : MeasAssigned where
  target : (encList encIntBin),
  ctx : encMeasStepCtx,
  base : encBits

/-- Uniform `ComputableInOWithOutput` runtime and global `PolyBounded` workspace bound for
`evalMeasPayload`,
running in `(r_u * (2 ^ maxGroupDim + 1) + 1) * P` steps and `P` workspace. -/
theorem exists_computableInO_measPayload :
    ∃ P : List ℤ × MeasStepCtx → ℕ,
      PolyBounded (fun wc => (encProd (encList encIntBin) encMeasStepCtx wc).length) P ∧
      ComputableInOWithOutput evalMeasPayload (encProd (encList encIntBin) encMeasStepCtx)
        (encSilentOption encIntTable)
        (fun wc =>
          let ctx := wc.2
          (ctx.numGroups * (2 ^ maxGroupDim ctx.numVars ctx.numGroups ctx.varGroups + 1) + 1) *
            P wc)
        P := by
  let eWC := encProd (encList encIntBin) encMeasStepCtx
  have hru_wc : ComputableInPolyTime (fun wc : List ℤ × MeasStepCtx => wc.2.numGroups)
      eWC encUnary := by fun_prop
  have hprepS : ComputableInPolyTime
      (fun p : (List ℤ × MeasStepCtx) × ℕ =>
        ((p.1.2.groupMeasMatrices.getD p.2 [],
          (p.1.1.drop (p.2 * p.1.2.measRows)).take p.1.2.measRows),
          min (2 * p.1.2.numVars) (p.1.2.varGroups.getD p.2 []).length))
      (encProd eWC encUnary)
      (encProd (encProd (encList (encList encIntBin)) (encList encIntBin)) encUnary) := by fun_prop
  have hM_pr := fst (encList (encList encIntBin)) (encList encIntBin)
  have ht_pr := snd (encList (encList encIntBin)) (encList encIntBin)
  obtain ⟨ovS, hovS_pb, hovS_eq⟩ :=
    BooleanMeasurements.exists_polyBounded_searchCertificate_time hM_pr ht_pr
  have hSBase : (BooleanMeasurements.searchCertificate hM_pr ht_pr).FactorTimePolySpace
      (fun p => 2 ^ p.2 + 1) :=
    .of_polyBounded hovS_pb (BooleanMeasurements.polyBounded_searchCertificate_space hM_pr ht_pr)
      fun p => (hovS_eq p).le
  obtain ⟨_, hPass1⟩ := exists_factorTimePolySpace_groupMap
    (D := fun wc => maxGroupDim wc.2.numVars wc.2.numGroups wc.2.varGroups) hru_wc
    (hSBase.comp_polyPre hprepS fun _ => Nat.succ_pos _) fun wc g hg => Nat.succ_le_succ
      (Nat.pow_le_pow_right Nat.zero_lt_two
        (min_length_le_maxGroupDim (n' := wc.2.numVars) (vGroups_t := wc.2.varGroups) hg))
  let eWR := encProd eWC (encList (encSilentOption encBits))
  have hcond : ComputableInPolyTime
      (fun wr : (List ℤ × MeasStepCtx) × List (Option (List Bool)) => wr.2.all Option.isSome)
      eWR encBool := by fun_prop
  have hxStar : ComputableInPolyTime
      (fun wr : (List ℤ × MeasStepCtx) × List (Option (List Bool)) =>
        MeasAssigned.mk wr.1.1 wr.1.2 (buildBaseAssignment wr.1.2.numVars wr.1.2.numGroups
          wr.1.2.varGroups (wr.2.map fun o => o.getD [])))
      eWR encMeasAssigned := by fun_prop
  have hru_wx : ComputableInPolyTime (fun wx : MeasAssigned => wx.ctx.numGroups)
      encMeasAssigned encUnary := by fun_prop
  let eWXG := encProd encMeasAssigned encUnary
  have hJ_g : ComputableInPolyTime (fun p : MeasAssigned × ℕ => p.1.ctx.jetOrder)
      eWXG encUnary := by fun_prop
  have hℓ_g : ComputableInPolyTime (fun p : MeasAssigned × ℕ => p.1.ctx.precision)
      eWXG encUnary := by fun_prop
  have hd_g : ComputableInPolyTime (fun p : MeasAssigned × ℕ =>
      min (2 * p.1.ctx.numVars) (p.1.ctx.varGroups.getD p.2 []).length) eWXG encUnary := by fun_prop
  have hctx_g : ComputableInPolyTime (fun p : MeasAssigned × ℕ =>
      ({ numVars := p.1.ctx.numVars, jetOrder := p.1.ctx.jetOrder, precision := p.1.ctx.precision,
         maxDegree := p.1.ctx.maxDegree, toNodeScale := p.1.ctx.toNodeScale,
         varGroup := p.1.ctx.varGroups.getD p.2 [],
         measMatrix := p.1.ctx.groupMeasMatrices.getD p.2 [],
         targetMeas := (p.1.target.drop (p.2 * p.1.ctx.measRows)).take p.1.ctx.measRows,
         indE := p.1.ctx.indE, indU := p.1.ctx.indU, baseAssignment := p.1.base,
         groupEqs := p.1.ctx.groupEqLists.getD p.2 [] } : GroupEvalCtx))
      eWXG encGroupEvalCtx := by fun_prop
  obtain ⟨Pg0, hPg0_pb, hstreamOne⟩ := CommonCountingAccum.computableInO_streamGroupJetSum
    hJ_g hℓ_g hd_g hctx_g computableInPolyTime_evalGroupFactorJet
  obtain ⟨_, hGrpJets⟩ := exists_factorTimePolySpace_groupMap
    (D := fun wx => maxGroupDim wx.ctx.numVars wx.ctx.numGroups wx.ctx.varGroups)
    (cf := ⟨_, Pg0, hstreamOne⟩) hru_wx (.of_polyBounded hPg0_pb hPg0_pb fun _ => le_rfl)
    fun wx g hg => Nat.succ_le_succ (Nat.pow_le_pow_right Nat.zero_lt_two
      (min_length_le_maxGroupDim (n' := wx.ctx.numVars) (vGroups_t := wx.ctx.varGroups) hg))
  have hprodSome : ComputableInPolyTime
      (fun wj : MeasAssigned × List JetRows =>
        some (CommonCountingAccum.prodJet wj.1.ctx.jetOrder wj.1.ctx.precision wj.2))
      (encProd encMeasAssigned (encList encIntTable)) (encSilentOption encIntTable) := by fun_prop
  let K (wc : List ℤ × MeasStepCtx) : ℕ :=
    wc.2.numGroups * (2 ^ maxGroupDim wc.2.numVars wc.2.numGroups wc.2.varGroups + 1) + 1
  have hIdWX : (NativeCertificate.linear (ei := encMeasAssigned)
      (ComputableInOWithOutput.of_eq fun _ => rfl)).FactorTimePolySpace
        (fun wx => K (wx.target, wx.ctx)) :=
    (NativeCertificate.FactorTimePolySpace.ofIsPolynomial
      (NativeCertificate.linear_isPolynomial (ei := encMeasAssigned)
        (ComputableInOWithOutput.of_eq fun _ => rfl))).mono
      fun _ => Nat.succ_pos _
  have hYesWR := ((hIdWX.prod_same hGrpJets).comp_ofPolyTime
    (fun _ => Nat.succ_pos _) hprodSome).comp_polyPre hxStar fun _ => Nat.succ_pos _
  have hBrWR := NativeCertificate.FactorTimePolySpace.branch (K := fun wr => K wr.1)
    ((NativeCertificate.FactorTimePolySpace.ofPolyTime hcond).mono fun _ => Nat.succ_pos _)
    hYesWR (fun _ _ => le_rfl)
    ((NativeCertificate.FactorTimePolySpace.ofPolyTime
      (const (encIn := eWR) (encOut := encSilentOption encIntTable) none)).mono
        fun _ => Nat.succ_pos _)
  have hIdWC : (NativeCertificate.linear (ei := eWC)
      (ComputableInOWithOutput.of_eq fun _ => rfl)).FactorTimePolySpace K :=
    (NativeCertificate.FactorTimePolySpace.ofIsPolynomial
      (NativeCertificate.linear_isPolynomial (ei := eWC)
        (ComputableInOWithOutput.of_eq fun _ => rfl))).mono
      fun _ => Nat.succ_pos _
  have hFull := (((hIdWC.prod_same hPass1).comp hBrWR).mono_const (K' := K) 2
    fun _ => by dsimp only [K]; omega).congr (f' := evalMeasPayload) fun _ => rfl
  obtain ⟨e, hc⟩ := hFull.computableInO
  exact ⟨_, (PolyBounded.self.add (.const 1)).pow e, hc⟩

end LoopCertificates

end Cslib.Complexity.SubexponentialSAT.SparsePolyCounter
