/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.GenericRAM.Native.BooleanFold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
public import CslibFrontier.Computability.PolyTime.CommonCountingAccum.JetBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Fold
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Streaming local-Boolean group-sum jet accumulator (`streamGroupJetSum`)

Stage-3 streaming group-sum accumulator over `2 ^ d` local Boolean assignments (`BooleanFold`)
and shared accumulator-step certificate machinery for
`CslibFrontier.Computability.PolyTime.CommonCountingAccum`:

* `initJetStateCertificate`, `accumStepBodyCertificate`, `hasPolySpace_accumStepBodyCertificate`,
  `exists_accumStepBodyCertificate_time_le`: shared accumulator-step certificate combinators used
  by both `streamGroupJetSum` and `streamOuterJetAccum`.
* `groupSumBody`, `streamGroupJetSumPrefix`, `streamGroupJetSum`, `groupJetSumCertificate`:
  streaming `2 ^ d` group sum with prefix bit-length bounds, fixed-denominator clearing
  (`cast_streamGroupJetSum_cleared`), cross-group factorization
  (`toJetTable_prodJet_streamGroupJetSum`), explicit `ComputableInOWithOutput` bounds, and
  `ComputableInPolySpace`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §3.3–3.5, Lemma 3.2,
  Proposition 3.4, Appendix B.2 (pp. 22–26, 49)
-/

public section

namespace Cslib.CommonCountingAccum

open Cslib.BitString Cslib.GenericRAM Turing.MultiTapeTM

/-! ### 1. Shared `AccumStep` certificate helpers -/

section AccumStep

variable {ι α ω ρ : Type} {encIn : ι ↪ List Bool} {encCtx : α ↪ List Bool}
  {encΩ : ω ↪ List Bool} {encΡ : ρ ↪ List Bool}

/-- Initial loop-state certificate pairing `((J, ℓ), ctx)` with `zeroJet J ℓ`. -/
@[expose] noncomputable def initJetStateCertificate {J ℓ : ι → ℕ} {ctx : ι → α}
    (cJ : NativeCertificate J encIn encUnary) (cℓ : NativeCertificate ℓ encIn encUnary)
    (cctx : NativeCertificate ctx encIn encCtx) :
    NativeCertificate (fun x => (((J x, ℓ x), ctx x), zeroJet (J x) (ℓ x))) encIn
      (encJetAccum encCtx) :=
  (((cJ.prod cℓ).prod cctx).prod
    ((NativeCertificate.ofPolyTime zeroJet_polytime).comp (cJ.prod cℓ)))

/-- `initJetStateCertificate` is polynomial when its dimension and context certificates are. -/
theorem initJetStateCertificate_isPolynomial {J ℓ : ι → ℕ} {ctx : ι → α}
    {cJ : NativeCertificate J encIn encUnary} {cℓ : NativeCertificate ℓ encIn encUnary}
    {cctx : NativeCertificate ctx encIn encCtx}
    (hcJ : cJ.IsPolynomial) (hcℓ : cℓ.IsPolynomial) (hcctx : cctx.IsPolynomial) :
    (initJetStateCertificate cJ cℓ cctx).IsPolynomial :=
  NativeCertificate.prod_isPolynomial _ _ (NativeCertificate.prod_isPolynomial _ _
    (NativeCertificate.prod_isPolynomial _ _ hcJ hcℓ) hcctx)
    (NativeCertificate.comp_isPolynomial _ _ (NativeCertificate.ofPolyTime_isPolynomial _)
      (NativeCertificate.prod_isPolynomial _ _ hcJ hcℓ))

theorem prepareAccumEval_polyTime :
    ComputableInPolyTime
      (fun ((w, ((_, ctx), _)) : ω × (((ℕ × ℕ) × α) × JetRows)) => (ctx, w))
      (encProd encΩ (encJetAccum encCtx)) (encProd encCtx encΩ) := by
  polytime [encJetAccum]

/-- Polynomial-time combinator predicate for encoded accumulator updates. -/
abbrev CombPoly (combine : (ℕ × ℕ) → JetRows → ρ → JetRows) (encΡ : ρ ↪ List Bool) : Prop :=
  ComputableInPolyTime
    (fun (((dims, acc), y) : ((ℕ × ℕ) × JetRows) × ρ) => combine dims acc y)
    (encProd encJetWithDims encΡ) encIntTable

theorem applyAccumCombine_polyTime (combine : (ℕ × ℕ) → JetRows → ρ → JetRows)
    (hcomb : CombPoly combine encΡ) :
    ComputableInPolyTime
      (fun (((_, ((dims, _), acc)), y) : (ω × (((ℕ × ℕ) × α) × JetRows)) × ρ) =>
        combine dims acc y)
      (encProd (encProd encΩ (encJetAccum encCtx)) encΡ) encIntTable :=
  hcomb.comp (g := fun p : (ω × (((ℕ × ℕ) × α) × JetRows)) × ρ => ((p.1.2.1.1, p.1.2.2), p.2))
    (by polytime [encJetAccum, encJetWithDims])

/-- Generic single-step `NativeCertificate` updating the `JetRows` accumulator component. -/
@[expose] noncomputable def accumStepBodyCertificate (combine : (ℕ × ℕ) → JetRows → ρ → JetRows)
    (hcomb : CombPoly combine encΡ) {cb_eval : α × ω → ρ}
    (ceval : NativeCertificate cb_eval (encProd encCtx encΩ) encΡ) :
    NativeCertificate
      (fun ((w, ((dims, ctx), acc)) : ω × (((ℕ × ℕ) × α) × JetRows)) =>
        ((dims, ctx), combine dims acc (cb_eval (ctx, w))))
      (encProd encΩ (encJetAccum encCtx)) (encJetAccum encCtx) :=
  (NativeCertificate.linear
    ((ComputableInOWithOutput.fst
      (encProd (encProd encUnary encUnary) encCtx) encIntTable).comp_linear
      (ComputableInOWithOutput.snd encΩ (encJetAccum encCtx)))).prod
    ((NativeCertificate.ofPolyTime (applyAccumCombine_polyTime combine hcomb)).comp
      ((NativeCertificate.linear (ComputableInOWithOutput.of_eq fun _ => rfl)).prod
        (ceval.comp (NativeCertificate.ofPolyTime prepareAccumEval_polyTime))))

/-- `accumStepBodyCertificate` is polynomial when the evaluator certificate is polynomial. -/
private theorem accumStepBodyCertificate_isPolynomial (combine : (ℕ × ℕ) → JetRows → ρ → JetRows)
    (hcomb : CombPoly combine encΡ) {cb_eval : α × ω → ρ}
    {ceval : NativeCertificate cb_eval (encProd encCtx encΩ) encΡ} (hceval : ceval.IsPolynomial) :
    (accumStepBodyCertificate combine hcomb ceval).IsPolynomial :=
  NativeCertificate.prod_isPolynomial _ _ (NativeCertificate.linear_isPolynomial _)
    (NativeCertificate.comp_isPolynomial _ _ (NativeCertificate.ofPolyTime_isPolynomial _)
      (NativeCertificate.prod_isPolynomial _ _ (NativeCertificate.linear_isPolynomial _)
        (NativeCertificate.comp_isPolynomial _ _ hceval
          (NativeCertificate.ofPolyTime_isPolynomial _))))

/-- `accumStepBodyCertificate` preserves `HasPolySpace`. -/
theorem hasPolySpace_accumStepBodyCertificate (combine : (ℕ × ℕ) → JetRows → ρ → JetRows)
    (hcomb : CombPoly combine encΡ) {cb_eval : α × ω → ρ}
    {ceval : NativeCertificate cb_eval (encProd encCtx encΩ) encΡ} (hceval : HasPolySpace ceval) :
    HasPolySpace (accumStepBodyCertificate combine hcomb ceval) :=
  hasPolySpace_prod .self (hasPolySpace_comp (NativeCertificate.ofPolyTime_isPolynomial _).2
    (hasPolySpace_prod .self (hasPolySpace_comp hceval
      (NativeCertificate.ofPolyTime_isPolynomial _).2)))

/-- Single-step time of `accumStepBodyCertificate` is bounded by `ceval.time` plus a polynomial in
the encoded loop state length. -/
theorem exists_accumStepBodyCertificate_time_le (combine : (ℕ × ℕ) → JetRows → ρ → JetRows)
    (hcomb : CombPoly combine encΡ) {cb_eval : α × ω → ρ}
    {ceval : NativeCertificate cb_eval (encProd encCtx encΩ) encΡ} (hceval : HasPolySpace ceval) :
    ∃ c_b d_b : ℕ, ∀ (w : ω) (dims : ℕ × ℕ) (ctx : α) (acc : JetRows),
      (accumStepBodyCertificate combine hcomb ceval).time (w, ((dims, ctx), acc)) ≤
        ceval.time (ctx, w) +
          c_b * ((encProd encΩ (encJetAccum encCtx) (w, ((dims, ctx), acc))).length + 1) ^ d_b := by
  let cPrep := NativeCertificate.ofPolyTime
    (prepareAccumEval_polyTime (encCtx := encCtx) (encΩ := encΩ))
  let cComb := NativeCertificate.ofPolyTime
    (applyAccumCombine_polyTime (encCtx := encCtx) (encΩ := encΩ) combine hcomb)
  have hcPrep := NativeCertificate.ofPolyTime_isPolynomial
    (prepareAccumEval_polyTime (encCtx := encCtx) (encΩ := encΩ))
  have hcComb := NativeCertificate.ofPolyTime_isPolynomial
    (applyAccumCombine_polyTime (encCtx := encCtx) (encΩ := encΩ) combine hcomb)
  have hcArg_sp : HasPolySpace
      ((NativeCertificate.linear (ComputableInOWithOutput.of_eq fun _ => rfl)).prod
        (ceval.comp cPrep)) :=
    hasPolySpace_prod .self (hasPolySpace_comp hceval hcPrep.2)
  have hover_pb : PolyBounded (fun st => (encProd encΩ (encJetAccum encCtx) st).length)
      (fun st => 2 * (encProd encΩ (encJetAccum encCtx) st).length + cPrep.time st +
        cComb.time (st, cb_eval (st.2.1.2, st.1))) := by
    growth_poly [NativeCertificate.polyBounded_length_of_space hcArg_sp]
  obtain ⟨c_b, d_b, hle⟩ := hover_pb.exists_le
  refine ⟨c_b, d_b, fun w dims ctx acc => ?_⟩
  have h := hle (w, (dims, ctx), acc)
  simp only [accumStepBodyCertificate, NativeCertificate.prod_time, NativeCertificate.comp_time,
    NativeCertificate.linear_time]
  rw [show NativeCertificate.ofPolyTime prepareAccumEval_polyTime = cPrep from rfl,
    show NativeCertificate.ofPolyTime (applyAccumCombine_polyTime combine hcomb) = cComb from rfl]
  dsimp only [Function.comp_def] at h ⊢; omega

end AccumStep

/-! ### 2. Streaming local-Boolean group sum (`streamGroupJetSum`) -/

section GroupJetSum

variable {ι α : Type} {encIn : ι ↪ List Bool} {encCtx : α ↪ List Bool}

section Spec
variable (evalGroupProd : α × (ℕ × List Bool) → JetRows)

/-- Single-assignment body for `streamGroupJetSum`: retains `((J, ℓ), ctx)` and adds
`evalGroupProd (ctx, (p.width, p.word))` via `addJet`. -/
@[expose] def groupSumBody (p : BooleanFold.CallbackInput (((ℕ × ℕ) × α) × JetRows)) :
    ((ℕ × ℕ) × α) × JetRows :=
  let (((J, ℓ), ctx), acc) := p.acc
  (((J, ℓ), ctx), addJet J ℓ acc (evalGroupProd (ctx, (p.width, p.word))))

/-- Live `(J × ℓ)` jet accumulator after visiting the first `j` local-Boolean assignments. -/
@[expose] def streamGroupJetSumPrefix (J ℓ d j : ℕ) (ctx : α) : JetRows :=
  (BooleanFold.runPrefix (groupSumBody evalGroupProd) d j (((J, ℓ), ctx), zeroJet J ℓ)).2.acc.2

/-- Streaming local-Boolean group sum over all `2 ^ d` assignments of unary dimension `d` via
`BooleanFold.run` ([OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Lemma 3.2,
Proposition 3.4, and Appendix B.2, p. 49). -/
@[expose] def streamGroupJetSum (J ℓ d : ℕ) (ctx : α) : JetRows :=
  (BooleanFold.run (groupSumBody evalGroupProd) d (((J, ℓ), ctx), zeroJet J ℓ)).2.acc.2

private theorem streamGroupJetSumRunPrefix_snd_acc_foldl (J ℓ d j : ℕ) (ctx : α) :
    (BooleanFold.runPrefix (groupSumBody evalGroupProd) d j (((J, ℓ), ctx), zeroJet J ℓ)).2.acc =
      (((J, ℓ), ctx), rangeAddJet J ℓ j fun i => evalGroupProd (ctx, (d, lowBits d i))) :=
  (BooleanFold.prefix_accumulator (groupSumBody evalGroupProd) d j _).trans
    (List.foldl_keep_fst (fun (par : (ℕ × ℕ) × α) acc i =>
      addJet par.1.1 par.1.2 acc (evalGroupProd (par.2, (d, lowBits d i))))
      ((J, ℓ), ctx) (List.range j) (zeroJet J ℓ))

theorem streamGroupJetSumPrefix_eq_foldl (J ℓ d j : ℕ) (ctx : α) :
    streamGroupJetSumPrefix evalGroupProd J ℓ d j ctx =
      (List.range j).foldl
        (fun acc i => addJet J ℓ acc (evalGroupProd (ctx, (d, lowBits d i)))) (zeroJet J ℓ) :=
  congrArg Prod.snd (streamGroupJetSumRunPrefix_snd_acc_foldl evalGroupProd J ℓ d j ctx)

theorem toJetTable_streamGroupJetSum_eq_sum (J ℓ d : ℕ) (ctx : α) :
    toJetTable J ℓ (streamGroupJetSum evalGroupProd J ℓ d ctx) =
      ∑ x : BitString d, toJetTable J ℓ (evalGroupProd (ctx, (d, List.ofFn x))) := by
  have hfold : streamGroupJetSum evalGroupProd J ℓ d ctx =
      (enumList d).foldl (fun acc w => addJet J ℓ acc (evalGroupProd (ctx, (d, w))))
        (zeroJet J ℓ) :=
    congrArg Prod.snd ((BooleanFold.run_accumulator (groupSumBody evalGroupProd) d _).trans
      (List.foldl_keep_fst (fun (par : (ℕ × ℕ) × α) acc w =>
        addJet par.1.1 par.1.2 acc (evalGroupProd (par.2, (d, w))))
        ((J, ℓ), ctx) (enumList d) (zeroJet J ℓ)))
  rw [hfold, toJetTable_foldl_addJet, toJetTable_zeroJet, zero_add, enumList_eq_map_ofFn,
    List.map_map, Function.comp_def, ← List.sum_toFinset _ (nodup_enum d),
    show (enum d).toFinset = Finset.univ by ext; simp only [List.mem_toFinset, mem_enum,
      Finset.mem_univ]]

theorem isTableShape_streamGroupJetSumPrefix (J ℓ d j : ℕ) (ctx : α) :
    IsTableShape J ℓ (streamGroupJetSumPrefix evalGroupProd J ℓ d j ctx) := by
  rw [streamGroupJetSumPrefix_eq_foldl]; exact isTableShape_rangeAddJet J ℓ j _

theorem isTableShape_streamGroupJetSum (J ℓ d : ℕ) (ctx : α) :
    IsTableShape J ℓ (streamGroupJetSum evalGroupProd J ℓ d ctx) :=
  isTableShape_streamGroupJetSumPrefix evalGroupProd J ℓ d (2 ^ d) ctx

/-- All-prefix encoded bit-length bound for `streamGroupJetSumPrefix` (Appendix B.2, p. 49). -/
theorem length_encJetRows_streamGroupJetSumPrefix_le {J ℓ d j M_group : ℕ} (ctx : α)
    (hj : j ≤ 2 ^ d) (hM : ∀ word, word.length = d → ∀ j' < J, ∀ u' < ℓ,
      (rowEntry (evalGroupProd (ctx, (d, word))) j' u').natAbs ≤ M_group) :
    (encIntTable (streamGroupJetSumPrefix evalGroupProd J ℓ d j ctx)).length ≤
      J * (2 * (ℓ * (2 * (d + 1 + M_group.size) + 3)) + 1) := by
  rw [streamGroupJetSumPrefix_eq_foldl, ← Nat.size_pow (n := d)]
  exact length_encJetRows_rangeAddJet_le hj fun i _ => hM _ (length_lowBits d i)

end Spec

/-- Fixed-denominator clearing for `streamGroupJetSum` (Appendix B.2, p. 49, in `CommRing K`). -/
theorem cast_streamGroupJetSum_cleared {J ℓ d m_g : ℕ} {K : Type*} [CommRing K]
    (Γ : ℤ) (evalGroupProd : α × (ℕ × List Bool) → JetRows) (ctx : α)
    (A_rat : BitString d → JetTable J ℓ K)
    (hA : ∀ x : BitString d, (Γ ^ m_g) • A_rat x =
      JetTable.castRingHom K (toJetTable J ℓ (evalGroupProd (ctx, (d, List.ofFn x))))) :
    (Γ ^ m_g) • (∑ x : BitString d, A_rat x) =
      JetTable.castRingHom K (toJetTable J ℓ (streamGroupJetSum evalGroupProd J ℓ d ctx)) := by
  rw [toJetTable_streamGroupJetSum_eq_sum, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => hA x

/-- Lemma 3.2 cross-group distributive factorization ([OpenAI, *The Exponential Time Hypothesis is
False*][OpenAI2026ETH], §3.3, pp. 22–23). -/
theorem toJetTable_prodJet_streamGroupJetSum {J ℓ r : ℕ} (d : Fin r → ℕ)
    (evalGroup : Fin r → (α × (ℕ × List Bool) → JetRows)) (ctx : α) :
    toJetTable J ℓ
        (prodJet J ℓ (List.ofFn fun g => streamGroupJetSum (evalGroup g) J ℓ (d g) ctx)) =
      ∑ x : ∀ g : Fin r, BitString (d g),
        ∏ g : Fin r, toJetTable J ℓ (evalGroup g (ctx, (d g, List.ofFn (x g)))) := by
  rw [toJetTable_prodJet, List.map_ofFn, Fin.prod_ofFn]
  simp only [Function.comp_def, toJetTable_streamGroupJetSum_eq_sum]
  exact Fintype.prod_sum fun g y => toJetTable J ℓ (evalGroup g (ctx, (d g, List.ofFn y)))

theorem combineGroupAdd_polyTime : ComputableInPolyTime
    (fun ((((J, ℓ), acc), y) : ((ℕ × ℕ) × JetRows) × JetRows) => addJet J ℓ acc y)
    (encProd encJetWithDims encIntTable) encIntTable := addJet_polytime

/-- Single-step `BooleanFold` body certificate for `streamGroupJetSum`. -/
noncomputable abbrev groupSumBodyCertificate {evalGroupProd : α × (ℕ × List Bool) → JetRows}
    (cprod : NativeCertificate evalGroupProd (encGroupProdInput encCtx) encIntTable) :
    NativeCertificate (groupSumBody evalGroupProd)
      (BooleanFold.encCallbackInput (encJetAccum encCtx)) (encJetAccum encCtx) :=
  ((accumStepBodyCertificate (ρ := JetRows)
      (fun p acc y => addJet p.1 p.2 acc y) combineGroupAdd_polyTime cprod).comp
    (NativeCertificate.linear (ComputableInOWithOutput.of_eq
      (f := fun p : BooleanFold.CallbackInput (((ℕ × ℕ) × α) × JetRows) =>
        ((p.width, p.word), p.acc)) fun _ => rfl))).congr
    fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩, _⟩ => rfl

/-- Uniform `NativeCertificate` for `streamGroupJetSum`, built via `BooleanFold.certificate`. -/
@[expose] noncomputable def groupJetSumCertificate {J ℓ d : ι → ℕ} {ctx : ι → α}
    {evalGroupProd : α × (ℕ × List Bool) → JetRows}
    (cJ : NativeCertificate J encIn encUnary) (cℓ : NativeCertificate ℓ encIn encUnary)
    (cd : NativeCertificate d encIn encUnary) (cctx : NativeCertificate ctx encIn encCtx)
    (cprod : NativeCertificate evalGroupProd (encGroupProdInput encCtx) encIntTable) :
    NativeCertificate (fun x => streamGroupJetSum evalGroupProd (J x) (ℓ x) (d x) (ctx x))
      encIn encIntTable :=
  NativeCertificate.snd ((NativeCertificate.snd
    (BooleanFold.certificate cd (initJetStateCertificate cJ cℓ cctx)
      (groupSumBodyCertificate cprod))).post
    (BooleanFold.encStreamAcc_acc_inO (encJetAccum encCtx)))

private theorem groupJetSum_run_inO {J ℓ d : ι → ℕ} {ctx : ι → α}
    {evalGroupProd : α × (ℕ × List Bool) → JetRows}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) (hctx : ComputableInPolyTime ctx encIn encCtx)
    {cprod : NativeCertificate evalGroupProd (encGroupProdInput encCtx) encIntTable}
    (hcprod_sp : HasPolySpace cprod) (R : ι → ℕ) (ct dt : ℕ)
    (hR : ∀ x j, j ≤ 2 ^ d x → (BooleanFold.visitCertificate (groupSumBodyCertificate cprod)).time
      (BooleanFold.runPrefix (groupSumBody evalGroupProd) (d x) j
        (((J x, ℓ x), ctx x), zeroJet (J x) (ℓ x))) ≤
      R x + ct * ((BooleanFold.encStreamState (encJetAccum encCtx)
        (BooleanFold.runPrefix (groupSumBody evalGroupProd) (d x) j
          (((J x, ℓ x), ctx x), zeroJet (J x) (ℓ x)))).length + 1) ^ dt) :
    ∃ P : ι → ℕ, PolyBounded (fun x => (encIn x).length) P ∧
      ComputableInOWithOutput (fun x => streamGroupJetSum evalGroupProd (J x) (ℓ x) (d x) (ctx x))
        encIn encIntTable (fun x => (2 ^ d x + 1) * (R x + P x)) P := by
  obtain ⟨M_bits, hM_pb, hM_le⟩ := exists_natAbs_rowEntry_le_two_pow
    (NativeCertificate.polyBounded_length_of_space hcprod_sp)
    (L := fun x => 2 * (encCtx (ctx x)).length + 3 * d x + 2) (by growth_poly)
  let B_acc : ι → ℕ := fun x => J x * (2 * (ℓ x * (2 * ((d x + 1) + (M_bits x + 1)) + 3)) + 1)
  let B_inner : ι → ℕ := fun x =>
    (10 * d x + 8 * J x + 0) + (4 * ℓ x + 2 * (encCtx (ctx x)).length + 8) + B_acc x
  have hBinner_pb : PolyBounded (fun x => (encIn x).length) B_inner := by growth_poly
  have hB : ∀ x j, j ≤ 2 ^ d x → (BooleanFold.encStreamAcc (encJetAccum encCtx)
      (BooleanFold.runPrefix (groupSumBody evalGroupProd) (d x) j
        (((J x, ℓ x), ctx x), zeroJet (J x) (ℓ x))).2).length ≤ B_inner x := fun x j hj => by
    have hacc_len :
        (encIntTable (streamGroupJetSumPrefix evalGroupProd (J x) (ℓ x) (d x) j (ctx x))).length ≤
          B_acc x := by
      have h := length_encJetRows_streamGroupJetSumPrefix_le evalGroupProd
        (J := J x) (ℓ := ℓ x) (M_group := 2 ^ M_bits x) (ctx x) hj fun word hw j' _ u' _ =>
          hM_le x (ctx x, (d x, word)) (by enc_len [hw]) j' u'
      rwa [Nat.size_pow] at h
    have hw := BooleanFold.prefix_width (groupSumBody evalGroupProd) (d x) j
      (((J x, ℓ x), ctx x), zeroJet (J x, ℓ x).1 (J x, ℓ x).2)
    have hf := congrArg Prod.fst
      (streamGroupJetSumRunPrefix_snd_acc_foldl evalGroupProd (J x) (ℓ x) (d x) j (ctx x))
    have hpair : (BooleanFold.runPrefix (groupSumBody evalGroupProd) (d x) j
        (((J x, ℓ x), ctx x), zeroJet (J x) (ℓ x))).2 =
        ⟨d x, (((J x, ℓ x), ctx x),
          streamGroupJetSumPrefix evalGroupProd (J x) (ℓ x) (d x) j (ctx x))⟩ :=
      BooleanFold.StreamAcc.ext hw (Prod.ext hf rfl)
    rw [hpair]; dsimp only [B_inner, B_acc] at hacc_len ⊢
    enc_len [BooleanFold.encStreamAcc_apply, BooleanFold.encStreamAccFields]
  have hcd := NativeCertificate.ofPolyTime_isPolynomial hd
  have hclk_poly := NativeCertificate.comp_isPolynomial BooleanFold.clock (.ofPolyTime hd)
    ⟨.self, .self⟩ hcd
  have hvisit_sp : HasPolySpace (BooleanFold.visitCertificate (groupSumBodyCertificate cprod)) :=
    hasPolySpace_prod .self (hasPolySpace_comp
      (hasPolySpace_comp (hasPolySpace_accumStepBodyCertificate
        (fun p acc y => addJet p.1 p.2 acc y) combineGroupAdd_polyTime hcprod_sp) .self)
      (NativeCertificate.ofPolyTime_isPolynomial _).2)
  obtain ⟨P, hP_pb, hcomp⟩ := computableInO_snd_indexFold_polyOverhead
    (BooleanFold.clock.comp (.ofPolyTime hd))
    (((NativeCertificate.ofPolyTime hd).prod
      (initJetStateCertificate (.ofPolyTime hJ) (.ofPolyTime hℓ) (.ofPolyTime hctx))).post
        (BooleanFold.encStreamAcc_mk_deg (encJetAccum encCtx)).inO_one)
    (BooleanFold.visitCertificate (groupSumBodyCertificate cprod)) hclk_poly
    (NativeCertificate.post_isPolynomial _ _ (NativeCertificate.prod_isPolynomial _ _ hcd
      (initJetStateCertificate_isPolynomial
        (NativeCertificate.ofPolyTime_isPolynomial hJ)
        (NativeCertificate.ofPolyTime_isPolynomial hℓ)
        (NativeCertificate.ofPolyTime_isPolynomial hctx))))
    hvisit_sp hBinner_pb hB R ct dt hR
  exact ⟨P, hP_pb, (NativeCertificate.snd
    ((⟨_, _, hcomp⟩ : NativeCertificate _ encIn _).post
      (BooleanFold.encStreamAcc_acc_inO (encJetAccum encCtx)))).computes⟩

/-- Explicit `ComputableInOWithOutput` time `O((2 ^ d + 1) * P)` and space `O(P)` bound for
`streamGroupJetSum`. -/
theorem computableInO_streamGroupJetSum {J ℓ d : ι → ℕ} {ctx : ι → α}
    {evalGroupProd : α × (ℕ × List Bool) → JetRows}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) (hctx : ComputableInPolyTime ctx encIn encCtx)
    (hprod : ComputableInPolyTime evalGroupProd
      (encGroupProdInput encCtx) encIntTable) :
    ∃ P : ι → ℕ, PolyBounded (fun x => (encIn x).length) P ∧
      ComputableInOWithOutput (fun x => streamGroupJetSum evalGroupProd (J x) (ℓ x) (d x) (ctx x))
        encIn encIntTable (fun x => (2 ^ d x + 1) * P x) P := by
  have hcprod := NativeCertificate.ofPolyTime_isPolynomial hprod
  obtain ⟨ct, dt, hvt⟩ := (BooleanFold.visitCertificate_isPolynomial _
    (NativeCertificate.congr_isPolynomial _ _
      (NativeCertificate.comp_isPolynomial _ _
        (accumStepBodyCertificate_isPolynomial
          (fun p acc y => addJet p.1 p.2 acc y) combineGroupAdd_polyTime hcprod)
        (NativeCertificate.linear_isPolynomial _)))).1.exists_le
  obtain ⟨P, hP_pb, hcomp⟩ := groupJetSum_run_inO hJ hℓ hd hctx hcprod.2 (fun _ => 0) ct dt
    fun _ _ _ => by rw [zero_add]; exact hvt _
  exact ⟨P, hP_pb, hcomp.mono_le (fun _ => by rw [zero_add]) fun _ => le_rfl⟩

/-- Plain `ComputableInPolySpace` guarantee for `streamGroupJetSum`. -/
@[fun_prop] theorem computableInPolySpace_streamGroupJetSum {J ℓ d : ι → ℕ} {ctx : ι → α}
    {evalGroupProd : α × (ℕ × List Bool) → JetRows}
    (hJ : ComputableInPolyTime J encIn encUnary) (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) (hctx : ComputableInPolyTime ctx encIn encCtx)
    (hprod : ComputableInPolySpace evalGroupProd
      (encGroupProdInput encCtx) encIntTable) :
    ComputableInPolySpace (fun x => streamGroupJetSum evalGroupProd (J x) (ℓ x) (d x) (ctx x))
      encIn encIntTable := by
  obtain ⟨cprod, hcprod_sp⟩ := exists_cert_of_polySpace hprod
  let cv := BooleanFold.visitCertificate (groupSumBodyCertificate cprod)
  let runAt (x : ι) (i : ℕ) := BooleanFold.runPrefix (groupSumBody evalGroupProd) (d x) i
    (((J x, ℓ x), ctx x), zeroJet (J x) (ℓ x))
  obtain ⟨P, hP_pb, hcomp⟩ := groupJetSum_run_inO hJ hℓ hd hctx hcprod_sp
    (fun x => listMax (fun i => cv.time (runAt x i)) (List.range (2 ^ d x + 1))) 0 0
    fun x j hj => by
      simpa only [Nat.zero_mul, Nat.add_zero] using le_listMax (f := fun i => cv.time (runAt x i))
        (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact NativeCertificate.computableInPolySpace ⟨_, _, hcomp⟩ hP_pb

end GroupJetSum

end Cslib.CommonCountingAccum
