/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision
public import CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Encoding
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat.ModIndex
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UniformNat.LowerBound
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level PPT RLWE Search-to-Decision Reduction Step

**Intermediate step** toward `[LyubashevskyPeikertRegev2010]` / `[LyubashevskyPeikertRegev2013]`
(metadata-only references; primary PDFs were not inspected locally, no `CslibFrontierResults/`
entry is registered, and the full asymptotic general-cyclotomic and standard-assumption endpoint
remains open under `#13743` and `#5293`). Lifts the idealized concrete `PMF` / `ProbComp`
power-of-two Ring-LWE search-to-decision reduction of
`CslibFrontier.Crypto.Computational.RLWE.SearchToDecision` onto bit-encoded ciphertexts
(`encodeRLWEBatch`) with uniform classical strict polynomial-time (`IsPPTOn` / `IsPPT`)
certificates and eliminates the existential `(i₀, flip)` advice.

## Scope and modeling boundaries

* **Parameter regime:** power-of-two negacyclic dimension `d κ = 2 ^ m κ`, prime completely
  splitting moduli `2 * 2 ^ m κ ∣ q κ - 1`, a single Galois-invariant error law `χ κ`, uniform
  secret `s`, and unary polynomial-time schedules `2 ^ m`, `q`, `n_samp`.
* **Adversary and sampling model:** uniform classical strict PPT distinguishers and solvers
  (`IsPPT` / `IsPPTOn`) using approximate modular sampling via `ProbComp.sampleModNat` /
  `ProbComp.sampleModIndex` (exact only when the modulus divides `2 ^ width`) and fair-coin
  orientation `ProbComp.uniform Bool`.
* **Hardness assumption:** `decisionModuleLWE_of_searchRLWE` concludes rank-`1`
  `DecisionModuleLWE` from the **novel** asymptotic word assumption `RLWE.SearchRLWE` quantified
  over all unary polynomial-time sample schedules `M`, with concrete per-run success lower bound
  `1 / (4 * 2 ^ m)` (`rlwe_searchToDecision_word_concrete`).

## Main definitions

* `Cslib.Crypto.RLWE.reduceRLWESearchToDecisionWord`: uniform strict-PPT word-level RLWE
  search-to-decision reduction sampling `i₀` via `ProbComp.sampleModIndex width d` and `flip` via
  `ProbComp.uniform Bool`.

## Main results

* `Cslib.Crypto.RLWE.isPPTOn_reduceRLWESearchToDecisionWord`,
  `Cslib.Crypto.RLWE.isPPT_reduceRLWESearchToDecisionWord`: uniform strict-PPT certificates for
  `reduceRLWESearchToDecisionWord`.
* `Cslib.Crypto.RLWE.rlwe_searchToDecision_word_concrete`: concrete advice-free word-level
  search success lower bound with Hoeffding and total-variation sampling losses.
* `Cslib.Crypto.RLWE.decisionModuleLWE_of_searchRLWE`: intermediate asymptotic search-to-decision
  step from `RLWE.SearchRLWE` (over all unary polynomial-time sample schedules) to rank-`1`
  `DecisionModuleLWE`.

## References

Background references (metadata verified; primary PDFs were not inspected locally):

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2013], Journal of the ACM 60(6), 2013.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Cslib.Probability Probability Turing.MultiTapeTM
open scoped BigOperators NNReal _root_.Matrix

/-! ### Word-level probabilistic programs, `IsPPTOn`/`IsPPT`, and `CloseTo` bridges -/

private theorem closeTo_congr {γ : Type*} {μ₁ μ₂ ν₁ ν₂ : PMF γ} {ε₁ ε₂ : ENNReal}
    (hμ : μ₁ = μ₂) (hν : ν₁ = ν₂) (hε : ε₁ = ε₂) (h : CloseTo μ₂ ν₂ ε₂) :
    CloseTo μ₁ ν₁ ε₁ := by
  subst hμ hν hε
  exact h

private theorem closeTo_sampleModVec (k width q : ℕ) [NeZero q] :
    CloseTo (PMF.uniformOfFintype (Fin k → ZMod q))
      ((ProbComp.eval (OracleComp.replicate k (ProbComp.sampleModNat width q))).map
        fun l i => (l.getD i.val 0 : ZMod q))
      ((k : ENNReal) * ((q : ENNReal) / 2 ^ width)) := by
  have h := (ProbComp.closeTo_replicate_sampleModIndex k width q).map
    (fun (l : List ℕ) (i : Fin k) => (l.getD i.val 0 : ZMod q))
  rw [ProbComp.sampleModIndex_eq_sampleModNat width (NeZero.pos q), PMF.map_comp] at h
  have hid : ((fun (l : List ℕ) (i : Fin k) => (l.getD i.val 0 : ZMod q)) ∘
      fun v : Fin k → ZMod q => List.ofFn fun j => (v j).val) = id := by
    funext v i
    simp [List.getD_eq_getElem?_getD]
  rw [hid, PMF.map_id, mul_div_assoc] at h
  exact h

private theorem closeTo_sampleModPoly (d width q : ℕ) [NeZero q] :
    CloseTo (PMF.uniformOfFintype (Negacyclic (ZMod q) d))
      ((ProbComp.eval (OracleComp.replicate d (ProbComp.sampleModNat width q))).map
        fun l => (Negacyclic.ofCoeffs fun j => (l.getD j.val 0 : ZMod q)))
      ((d : ENNReal) * ((q : ENNReal) / 2 ^ width)) := by
  rw [← PMF.uniformOfFintype_map_equiv Negacyclic.coeffsEquiv.symm]
  have h := (closeTo_sampleModVec d width q).map Negacyclic.ofCoeffs
  rw [PMF.map_comp] at h
  refine closeTo_congr ?_ rfl rfl h
  congr 1

private theorem closeTo_sampleModMat (n_samp d width q : ℕ) [NeZero q] :
    CloseTo (PMF.uniformOfFintype (Fin n_samp → Fin d → ZMod q))
      ((ProbComp.eval
          (OracleComp.replicate n_samp
            (OracleComp.replicate d (ProbComp.sampleModNat width q)))).map
        fun ll t j => ((ll.getD t.val []).getD j.val 0 : ZMod q))
      ((n_samp : ENNReal) * ((d : ENNReal) * ((q : ENNReal) / 2 ^ width))) := by
  have h := CloseTo.iid (closeTo_sampleModVec d width q) n_samp
  rw [PMF.iid_uniformOfFintype, PMF.iid_map] at h
  refine closeTo_congr rfl ?_ rfl h
  rw [ProbComp.eval_replicate_iid, PMF.map_comp]
  congr 1
  funext g t j
  simp [List.getD_eq_getElem?_getD]

private noncomputable def rlweS2DTrialWord (d q ζ i₀ k g : ℕ) (flip : Bool) (width : ℕ)
    (adversary : List Bool → ProbComp Bool) (aRes bRes : List (List ℕ)) : ProbComp Bool := do
  let s'Raw ← OracleComp.replicate d (ProbComp.sampleModNat width q)
  let rRaw ← OracleComp.replicate aRes.length (ProbComp.sampleModNat width q)
  let uLists ← OracleComp.replicate aRes.length
    (OracleComp.replicate d (ProbComp.sampleModNat width q))
  let s' := (List.range d).map fun j => s'Raw.getD j 0 % q
  let r := (List.range aRes.length).map fun t => rRaw.getD t 0 % q
  let u := ((List.range aRes.length).map fun t =>
    (List.range d).map fun j => (uLists.getD t []).getD j 0 % q).flatten
  let b ← adversary (rlweTrialTransformResidues d q ζ i₀ k g s' r u aRes bRes)
  pure (if flip then !b else b)

private theorem isPPTOn_rlweS2DTrialWord {α : Type} {enc : α ↪ List Bool}
    {adversary : ℕ → List Bool → ProbComp Bool} (hadv : IsPPT encBool adversary)
    {κ d q ζ i₀ k g width : α → ℕ} {flip : α → Bool} {aRes bRes : α → List (List ℕ)}
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hi₀ : ComputableInPolyTime i₀ enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hg : ComputableInPolyTime g enc encUnary)
    (hflip : ComputableInPolyTime flip enc encBool)
    (hw : ComputableInPolyTime width enc encUnary)
    (ha : ComputableInPolyTime aRes enc encPolyVecResidues)
    (hb : ComputableInPolyTime bRes enc encPolyVecResidues) :
    IsPPTOn enc encBool fun x =>
      rlweS2DTrialWord (d x) (q x) (ζ x) (i₀ x) (k x) (g x) (flip x) (width x)
        (adversary (κ x)) (aRes x) (bRes x) := by
  unfold rlweS2DTrialWord
  refine IsPPTOn.bind_with (IsPPTOn.replicate (isPPTOn_sampleModNat hw hq) hd) ?_
  refine IsPPTOn.bind_with
    (IsPPTOn.replicate
      (isPPTOn_sampleModNat (hw.comp (ComputableInPolyTime.fst _ _))
        (hq.comp (ComputableInPolyTime.fst _ _)))
      (by realize_ppt)) ?_
  refine IsPPTOn.bind_with
    (IsPPTOn.replicate
      (IsPPTOn.replicate
        (isPPTOn_sampleModNat
          (hw.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
          (hq.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
        (hd.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
      (by realize_ppt)) ?_
  have hDet : ComputableInPolyTime
      (fun x : (((α × List ℕ) × List ℕ) × List (List ℕ)) =>
        rlweTrialTransformResidues (d x.1.1.1) (q x.1.1.1) (ζ x.1.1.1) (i₀ x.1.1.1)
          (k x.1.1.1) (g x.1.1.1)
          ((List.range (d x.1.1.1)).map fun j => x.1.1.2.getD j 0 % q x.1.1.1)
          ((List.range (aRes x.1.1.1).length).map fun t => x.1.2.getD t 0 % q x.1.1.1)
          (((List.range (aRes x.1.1.1).length).map fun t =>
            (List.range (d x.1.1.1)).map fun j =>
              (x.2.getD t []).getD j 0 % q x.1.1.1).flatten)
          (aRes x.1.1.1) (bRes x.1.1.1))
      (encProd (encProd (encProd enc (encList encNat)) (encList encNat))
        (encList (encList encNat)))
      encBits := by
    realize_ppt
  have hadvPrep := IsPPTOn.preprocess (hadv : IsPPTOn (encProd encUnary encBits) encBool
    (fun p => adversary p.1 p.2)) ((by realize_ppt : ComputableInPolyTime
      (fun x : (((α × List ℕ) × List ℕ) × List (List ℕ)) => κ x.1.1.1) _ encUnary).prod hDet)
  refine IsPPTOn.bind_with hadvPrep ?_
  apply ComputableInPolyTime.isPPTOn
  realize_ppt

private theorem rlweS2DTrial_eval_eq {m q n_samp : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (D' : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (i₀ : Fin (2 ^ m)) (k : ℕ) (hk : Odd k) (g : ZMod q)
    (B : Fin n_samp → Ciphertext (2 ^ m) q) :
    (rlweS2DTrial ζ hprim D' i₀ k hk g B).eval =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun s' =>
        (PMF.uniformOfFintype (Fin n_samp → ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (Fin n_samp → Fin (2 ^ m) → ZMod q)).bind fun u =>
            (D' fun t =>
              rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀) (r t) (u t)
                (rlweRerandomize s' (Ciphertext.mapAut k hk (B t)))).eval := by
  have hsampleEach (s' : Negacyclic (ZMod q) (2 ^ m)) :
      (ProbComp.sampleEach fun t : Fin n_samp =>
          rlweSlotShift ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀)
            (rlweRerandomize s' (Ciphertext.mapAut k hk (B t)))).eval =
        (PMF.pi fun _ : Fin n_samp => PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.pi fun _ : Fin n_samp => PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)).map
            fun u => fun t =>
              rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀) (r t) (u t)
                (rlweRerandomize s' (Ciphertext.mapAut k hk (B t))) := by
    rw [ProbComp.eval_sampleEach]
    have h1 : (PMF.pi fun t : Fin n_samp =>
          (rlweSlotShift ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀)
            (rlweRerandomize s' (Ciphertext.mapAut k hk (B t)))).eval) =
        (PMF.pi fun _ : Fin n_samp => PMF.uniformOfFintype (ZMod q)).bind fun r =>
          PMF.pi fun t : Fin n_samp =>
            (PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)).map fun u =>
              rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀) (r t) u
                (rlweRerandomize s' (Ciphertext.mapAut k hk (B t))) := by
      simp only [rlweSlotShift, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure]
      rw [PMF.pi_bind]
      rfl
    rw [h1]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    rw [← PMF.pi_map _ fun t u => rlweSlotShiftDet ζ hprim i₀
      (g + negacyclicCRTEquiv ζ hprim s' i₀) (r t) u
      (rlweRerandomize s' (Ciphertext.mapAut k hk (B t)))]
  simp only [rlweS2DTrial, ProbComp.eval_bind, ProbComp.eval_uniform, hsampleEach, pmf_norm]
  simp_rw [← PMF.pi_uniformOfFintype]

private theorem rlweS2DTrialWord_eval_eq {m q n_samp : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (i₀ : Fin (2 ^ m)) {k : ℕ} (hk : Odd k)
    (g : ZMod q) (flip : Bool) (width : ℕ) (adversary : List Bool → ProbComp Bool)
    (B : Fin n_samp → Ciphertext (2 ^ m) q) :
    (rlweS2DTrialWord (2 ^ m) q ζ.val i₀.val k g.val flip width adversary
        (List.ofFn fun t => polyResidues (B t).mask.coeffs)
        (List.ofFn fun t => polyResidues (B t).body.coeffs)).eval =
      ((ProbComp.eval (OracleComp.replicate (2 ^ m) (ProbComp.sampleModNat width q))).map
          fun l => (Negacyclic.ofCoeffs fun j => (l.getD j.val 0 : ZMod q))).bind
        fun s' =>
      ((ProbComp.eval (OracleComp.replicate n_samp (ProbComp.sampleModNat width q))).map
          fun l (t : Fin n_samp) => (l.getD t.val 0 : ZMod q)).bind
        fun r =>
      ((ProbComp.eval (OracleComp.replicate n_samp
          (OracleComp.replicate (2 ^ m) (ProbComp.sampleModNat width q)))).map
          fun ll (t : Fin n_samp) (j : Fin (2 ^ m)) =>
            ((ll.getD t.val []).getD j.val 0 : ZMod q)).bind
        fun u =>
      ((adversary (encodeRLWEBatch fun t =>
        rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀) (r t) (u t)
          (rlweRerandomize s' (Ciphertext.mapAut k hk (B t))))).eval).map
        fun b => if flip then !b else b := by
  dsimp only [rlweS2DTrialWord]
  rw [List.length_ofFn]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun s'Raw =>
    congrArg (PMF.bind _) (funext fun rRaw => congrArg (PMF.bind _) (funext fun uLists => ?_)))
  let s' : Negacyclic (ZMod q) (2 ^ m) :=
    Negacyclic.ofCoeffs fun j => (s'Raw.getD j.val 0 : ZMod q)
  let r : Fin n_samp → ZMod q := fun t => (rRaw.getD t.val 0 : ZMod q)
  let u : Fin n_samp → Fin (2 ^ m) → ZMod q := fun t j =>
    ((uLists.getD t.val []).getD j.val 0 : ZMod q)
  have hs' : ((List.range (2 ^ m)).map fun j => s'Raw.getD j 0 % q) = polyResidues s'.coeffs := by
    apply List.ext_getElem (by simp [polyResidues]) fun j hj _ => by
      simp [polyResidues, s', ZMod.val_natCast]
  have hr' : ((List.range n_samp).map fun t => rRaw.getD t 0 % q) =
      List.ofFn fun t => (r t).val := by
    apply List.ext_getElem (by simp) fun t ht _ => by
      simp [r, ZMod.val_natCast]
  have hu' : ((List.range n_samp).map fun t =>
        (List.range (2 ^ m)).map fun j => (uLists.getD t []).getD j 0 % q).flatten =
      (List.ofFn fun t => polyResidues (u t)).flatten := by
    congr 1
    apply List.ext_getElem (by simp) fun t ht _ => by
      apply List.ext_getElem (by simp [polyResidues]) fun j hj _ => by
        simp [polyResidues, u, ZMod.val_natCast]
  rw [hs', hr', hu', rlweTrialTransformResidues_eq ζ hprim i₀ hk g s' r u B]

private theorem closeTo_rlweS2DTrial_word {m q n_samp : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (i₀ : Fin (2 ^ m)) {k : ℕ} (hk : Odd k)
    (g : ZMod q) (flip : Bool) (width : ℕ) (adversary : List Bool → ProbComp Bool)
    (B : Fin n_samp → Ciphertext (2 ^ m) q) :
    CloseTo
      (rlweS2DTrial ζ hprim (orientDistinguisher flip fun P => adversary (encodeRLWEBatch P))
        i₀ k hk g B).eval
      (rlweS2DTrialWord (2 ^ m) q ζ.val i₀.val k g.val flip width adversary
        (List.ofFn fun t => polyResidues (B t).mask.coeffs)
        (List.ofFn fun t => polyResidues (B t).body.coeffs)).eval
      (((2 ^ m : ENNReal) + (n_samp : ENNReal) + (n_samp : ENNReal) * (2 ^ m : ENNReal)) *
        ((q : ENNReal) / 2 ^ width)) := by
  let D' : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool :=
    orientDistinguisher flip fun P => adversary (encodeRLWEBatch P)
  have hlhs : (rlweS2DTrial ζ hprim D' i₀ k hk g B).eval =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun s' =>
        (PMF.uniformOfFintype (Fin n_samp → ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (Fin n_samp → Fin (2 ^ m) → ZMod q)).bind fun u =>
            ((adversary (encodeRLWEBatch fun t =>
              rlweSlotShiftDet ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀) (r t) (u t)
                (rlweRerandomize s' (Ciphertext.mapAut k hk (B t))))).eval).map
              fun b => if flip then !b else b := by
    rw [rlweS2DTrial_eval_eq]
    refine congrArg (PMF.bind _) (funext fun s' =>
      congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun u => ?_)))
    cases flip
    · exact (PMF.map_id _).symm
    · simp [D', orientDistinguisher, ProbComp.eval_map]
  rw [hlhs, rlweS2DTrialWord_eval_eq]
  simpa only [Nat.cast_pow, Nat.cast_ofNat, add_mul, mul_assoc, add_assoc, add_zero] using
    CloseTo.bind (closeTo_sampleModPoly (2 ^ m) width q) fun s' _ =>
      CloseTo.bind (closeTo_sampleModVec n_samp width q) fun r _ =>
        CloseTo.bind (closeTo_sampleModMat n_samp (2 ^ m) width q) fun u _ =>
          CloseTo.refl _

@[local fun_prop]
private theorem computableInPolyTime_rlweS2DSamples {α : Type} {enc : α ↪ List Bool}
    {d q N n_samp : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hN : ComputableInPolyTime N enc encUnary)
    (hn : ComputableInPolyTime n_samp enc encUnary) :
    ComputableInPolyTime (fun x => rlweS2DSamples (d x) (q x) (N x) (n_samp x)) enc encUnary := by
  unfold rlweS2DSamples
  realize_ppt

private noncomputable def rlweS2DGuessWord (d q ζ i₀ : ℕ) (flip : Bool) (width n_samp N : ℕ)
    (adversary : List Bool → ProbComp Bool) (ab : List (List ℕ) × List (List ℕ)) (j g : ℕ) :
    ProbComp ℕ := do
  let results ← (List.range N).mapM fun rep =>
    let offset := ((j * q + g) * N + rep) * n_samp
    rlweS2DTrialWord d q ζ i₀ (findGaloisK d i₀ j) g flip width adversary
      ((ab.1.drop offset).take n_samp) ((ab.2.drop offset).take n_samp)
  pure ((results.filter fun b => b).length)

private noncomputable def rlweS2DSlotWord (d q ζ i₀ : ℕ) (flip : Bool) (width n_samp N : ℕ)
    (adversary : List Bool → ProbComp Bool) (ab : List (List ℕ) × List (List ℕ)) (j : ℕ) :
    ProbComp ℕ := do
  let counts ← (List.range q).mapM (rlweS2DGuessWord d q ζ i₀ flip width n_samp N adversary ab j)
  pure (maxCountGuess q counts)

private noncomputable def rlweS2DSolverWithAdviceWord (d q ζ n_samp N width : ℕ)
    (adversary : List Bool → ProbComp Bool) (i₀ : ℕ) (flip : Bool)
    (batchWord : List Bool) : ProbComp (List Bool) := do
  let ab := decodeRLWEBatchResidues (rlweS2DSamples d q N n_samp) d batchWord
  let sHat ← (List.range d).mapM
    (rlweS2DSlotWord d q ζ i₀ flip width n_samp N adversary ab)
  let coeffs := negacyclicInvEvalResidues d q ζ sHat
  pure ((Encoding.encList Turing.MultiTapeTM.encIntBin) (coeffs.map Nat.cast))

private theorem isPPTOn_rlweS2DSolverWithAdviceWord {α : Type} {enc : α ↪ List Bool}
    {adversary : ℕ → List Bool → ProbComp Bool} (hadv : IsPPT encBool adversary)
    {κ d q ζ n_samp N width i₀ : α → ℕ} {flip : α → Bool} {batchWord : α → List Bool}
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hζ : ComputableInPolyTime ζ enc encNat)
    (hn : ComputableInPolyTime n_samp enc encUnary)
    (hN : ComputableInPolyTime N enc encUnary)
    (hw : ComputableInPolyTime width enc encUnary)
    (hi₀ : ComputableInPolyTime i₀ enc encUnary)
    (hflip : ComputableInPolyTime flip enc encBool)
    (hbatch : ComputableInPolyTime batchWord enc encBits) :
    IsPPTOn enc encBits fun x =>
      rlweS2DSolverWithAdviceWord (d x) (q x) (ζ x) (n_samp x) (N x) (width x)
        (adversary (κ x)) (i₀ x) (flip x) (batchWord x) := by
  unfold rlweS2DSolverWithAdviceWord rlweS2DSlotWord rlweS2DGuessWord
  have htrials : IsPPTOn (encProd (encProd (encProd enc encUnary) encUnary) encUnary) encBool
      fun p =>
        let x := p.1.1.1
        let j := p.1.1.2
        let g := p.1.2
        let rep := p.2
        let ab := decodeRLWEBatchResidues (rlweS2DSamples (d x) (q x) (N x) (n_samp x))
          (d x) (batchWord x)
        let offset := ((j * q x + g) * N x + rep) * n_samp x
        rlweS2DTrialWord (d x) (q x) (ζ x) (i₀ x) (findGaloisK (d x) (i₀ x) j) g (flip x)
          (width x) (adversary (κ x))
          ((ab.1.drop offset).take (n_samp x)) ((ab.2.drop offset).take (n_samp x)) :=
    isPPTOn_rlweS2DTrialWord hadv (by realize_ppt) (by realize_ppt)
      (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt))
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  have hcounts : IsPPTOn (encProd enc encUnary) (encList encUnary) fun p =>
      (List.range (q p.1)).mapM (fun g => (do
        let results ← (List.range (N p.1)).mapM fun rep =>
          let ab := decodeRLWEBatchResidues (rlweS2DSamples (d p.1) (q p.1) (N p.1) (n_samp p.1))
            (d p.1) (batchWord p.1)
          let offset := ((p.2 * q p.1 + g) * N p.1 + rep) * n_samp p.1
          rlweS2DTrialWord (d p.1) (q p.1) (ζ p.1) (i₀ p.1)
            (findGaloisK (d p.1) (i₀ p.1) p.2) g (flip p.1) (width p.1) (adversary (κ p.1))
            ((ab.1.drop offset).take (n_samp p.1)) ((ab.2.drop offset).take (n_samp p.1))
        pure ((results.filter fun b => b).length))) := by
    refine IsPPTOn.mapMWith ?_ (by realize_ppt)
    refine IsPPTOn.bind_with (left := encList encBool)
      (IsPPTOn.mapMWith htrials (by realize_ppt)) ?_
    apply ComputableInPolyTime.isPPTOn
    realize_ppt
  have hsHat : IsPPTOn enc (encList encNat) fun x =>
      (List.range (d x)).mapM (fun j => (do
        let k := findGaloisK (d x) (i₀ x) j
        let counts ← (List.range (q x)).mapM (fun g => (do
          let results ← (List.range (N x)).mapM fun rep =>
            let ab := decodeRLWEBatchResidues (rlweS2DSamples (d x) (q x) (N x) (n_samp x))
              (d x) (batchWord x)
            let offset := ((j * q x + g) * N x + rep) * n_samp x
            rlweS2DTrialWord (d x) (q x) (ζ x) (i₀ x) k g (flip x) (width x) (adversary (κ x))
              ((ab.1.drop offset).take (n_samp x)) ((ab.2.drop offset).take (n_samp x))
          pure ((results.filter fun b => b).length)))
        pure (maxCountGuess (q x) counts))) := by
    refine IsPPTOn.mapMWith ?_ (by realize_ppt)
    refine IsPPTOn.bind_with (left := encList encUnary) hcounts ?_
    apply ComputableInPolyTime.isPPTOn
    exact ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
  refine IsPPTOn.bind_with (left := encList encNat) hsHat ?_
  apply ComputableInPolyTime.isPPTOn
  have hq_bin : ComputableInPolyTime (fun p : α × List ℕ => q p.1)
      (encProd enc (encList encNat)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (hq.comp (ComputableInPolyTime.fst _ _))
  realize_ppt

/-- Advice-free uniform strict-PPT word-level RLWE search-to-decision solver: deterministically
finds a `(2 * d)`-th root candidate via `findNegacyclicRoot d q`, samples the hybrid index `i₀`
via `ProbComp.sampleModIndex width d` (approximately uniform modulo `d`, exact when `d ∣ 2 ^ width`)
and orientation bit `flip` via `ProbComp.uniform Bool`, and runs the CRT multi-trial recovery
loop. -/
noncomputable def reduceRLWESearchToDecisionWord (d q n_samp N width : ℕ)
    (adversary : List Bool → ProbComp Bool) (batchWord : List Bool) :
    ProbComp (List Bool) := do
  let ζ := findNegacyclicRoot d q
  let i₀ ← ProbComp.sampleModIndex width d
  let flip ← ProbComp.uniform Bool
  rlweS2DSolverWithAdviceWord d q ζ n_samp N width adversary i₀ flip batchWord

/-- Uniform strict-PPT witness (`IsPPTOn`) for `reduceRLWESearchToDecisionWord`. -/
@[program_certificate, fun_prop]
theorem isPPTOn_reduceRLWESearchToDecisionWord {α : Type} {enc : α ↪ List Bool}
    {adversary : ℕ → List Bool → ProbComp Bool} (hadv : IsPPT encBool adversary)
    {κ d q n_samp N width : α → ℕ} {batchWord : α → List Bool}
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hn : ComputableInPolyTime n_samp enc encUnary)
    (hN : ComputableInPolyTime N enc encUnary)
    (hw : ComputableInPolyTime width enc encUnary)
    (hbatch : ComputableInPolyTime batchWord enc encBits) :
    IsPPTOn enc encBits fun x =>
      reduceRLWESearchToDecisionWord (d x) (q x) (n_samp x) (N x) (width x)
        (adversary (κ x)) (batchWord x) := by
  unfold reduceRLWESearchToDecisionWord
  refine IsPPTOn.bind_with (left := encUnary) (isPPTOn_sampleModIndex hw hd) ?_
  refine IsPPTOn.bind_with (left := encBool) (isPPTOn_uniform_bool _) ?_
  refine isPPTOn_rlweS2DSolverWithAdviceWord hadv
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt)

/-- Uniform strict-PPT witness (`IsPPT encBits`) for `reduceRLWESearchToDecisionWord`. -/
@[program_certificate]
theorem isPPT_reduceRLWESearchToDecisionWord
    {adversary : ℕ → List Bool → ProbComp Bool} (hadv : IsPPT encBool adversary)
    {d q n_samp N width : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hn : ComputableInPolyTime n_samp encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hw : ComputableInPolyTime width encUnary encUnary) :
    IsPPT encBits fun κ batchWord =>
      reduceRLWESearchToDecisionWord (d κ) (q κ) (n_samp κ) (N κ) (width κ)
        (adversary κ) batchWord :=
  (isPPTOn_reduceRLWESearchToDecisionWord hadv
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt)).isPPT

/-! ### Exact solver bridge, concrete reduction, and asymptotic step -/

private theorem closeTo_mapM_range_map {α : Type*} {β : Type} [Finite α]
    (k : ℕ) (μ : Fin k → PMF α) (mapf : Fin k → α → β) (prog : ℕ → ProbComp β)
    {ε : ENNReal} (hstep : ∀ i : Fin k, CloseTo ((μ i).map (mapf i)) (prog i.val).eval ε) :
    CloseTo ((PMF.pi μ).map fun X => List.ofFn fun i : Fin k => mapf i (X i))
      ((List.range k).mapM prog).eval (k * ε) := by
  rw [ProbComp.eval_mapM_range]
  have hct := (CloseTo.piFin hstep).map List.ofFn
  rwa [Probability.PMF.piFin_map, PMF.map_comp, Probability.PMF.piFin_eq_pi] at hct

private theorem filter_true_length_eq_trueCount {N : ℕ} (x : Fin N → Bool) :
    ((List.ofFn x).filter fun b => b).length = PrimeLWE.trueCount x := by
  rw [List.length_filter_eq_sum, List.map_ofFn, List.sum_ofFn, PrimeLWE.trueCount,
    Finset.card_filter, Finset.sum_boole]
  simp

private theorem rlweS2DTrial_eval_congr {m q n_samp : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (D₁ D₂ : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (hD : ∀ B, (D₁ B).eval = (D₂ B).eval) (i₀ : Fin (2 ^ m)) {k : ℕ} (hk : Odd k)
    (g : ZMod q) (B : Fin n_samp → Ciphertext (2 ^ m) q) :
    (rlweS2DTrial ζ hprim D₁ i₀ k hk g B).eval = (rlweS2DTrial ζ hprim D₂ i₀ k hk g B).eval := by
  rw [rlweS2DTrial_eval_eq, rlweS2DTrial_eval_eq]
  refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
    congrArg (PMF.bind _) (funext fun _ => hD _)))

private theorem encList_polyResidues_eq_encZModVec {d q : ℕ} [NeZero q] (v : Fin d → ZMod q) :
    encList encIntBin ((polyResidues v).map Nat.cast) = PrimeLWE.encZModVec d q v := by
  change List.flatMap (delimit ∘ encIntBin) ((polyResidues v).map Nat.cast) =
    List.flatMap (delimit ∘ PrimeLWE.encZMod q) (List.ofFn v)
  rw [polyResidues, List.map_ofFn]
  change List.flatMap (delimit ∘ encIntBin) (List.ofFn fun i : Fin d => ((v i).val : ℤ)) = _
  rw [show (List.ofFn fun i : Fin d => ((v i).val : ℤ)) =
      (List.ofFn v).map (fun a : ZMod q => (a.val : ℤ)) by
        rw [List.map_ofFn]
        rfl,
    List.flatMap_map]
  congr 1
  funext a
  change delimit (encIntBin (a.val : ℤ)) = delimit (encIntBin (a.cast : ℤ))
  rw [ZMod.cast_eq_val (R := ℤ)]

private theorem closeTo_rlweS2DSolverWithAdvice_inner {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (n_samp N width : ℕ)
    (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (adv : List Bool → ProbComp Bool)
    (hD : ∀ B : Fin n_samp → Ciphertext (2 ^ m) q,
      (D B).eval = (adv (encodeRLWEBatch B)).eval)
    (i₀ : Fin (2 ^ m)) (flip : Bool)
    (P : Fin (rlweS2DSamples (2 ^ m) q N n_samp) → Ciphertext (2 ^ m) q)
    (j : Fin (2 ^ m)) (g : Fin q) :
    CloseTo
      ((PMF.pi fun rep : Fin N =>
        (rlweS2DTrial ζ hprim (orientDistinguisher flip D) i₀
          (findGaloisK (2 ^ m) i₀.val j.val) (findGaloisK_spec m i₀ j).1 (g : ZMod q)
          (fun t => P (rlweBlockEquiv (2 ^ m) q N n_samp (j, g, rep, t)))).eval).map
        PrimeLWE.trueCount)
      (rlweS2DGuessWord (2 ^ m) q ζ.val i₀.val flip width n_samp N adv
        (decodeRLWEBatchResidues (rlweS2DSamples (2 ^ m) q N n_samp) (2 ^ m) (encodeRLWEBatch P))
        j.val g.val).eval
      ((N : ENNReal) * (((2 ^ m + n_samp + n_samp * 2 ^ m : ℕ) : ENNReal) *
        ((q : ENNReal) / 2 ^ width))) := by
  let k := findGaloisK (2 ^ m) i₀.val j.val
  let hk := (findGaloisK_spec m i₀ j).1
  let idealTrial := fun rep : Fin N => (rlweS2DTrial ζ hprim (orientDistinguisher flip D) i₀
    k hk (g : ZMod q) fun t => P (rlweBlockEquiv (2 ^ m) q N n_samp (j, g, rep, t))).eval
  let progTrial := fun rep : ℕ =>
    let ab := decodeRLWEBatchResidues (rlweS2DSamples (2 ^ m) q N n_samp) (2 ^ m)
      (encodeRLWEBatch P)
    let offset := ((j.val * q + g.val) * N + rep) * n_samp
    rlweS2DTrialWord (2 ^ m) q ζ.val i₀.val k g.val flip width adv
      ((ab.1.drop offset).take n_samp) ((ab.2.drop offset).take n_samp)
  have hrep : ∀ rep : Fin N, CloseTo ((idealTrial rep).map id) (progTrial rep.val).eval
      (((2 ^ m + n_samp + n_samp * 2 ^ m : ℕ) : ENNReal) * ((q : ENNReal) / 2 ^ width)) := by
    intro rep
    have hD' : ∀ B, (orientDistinguisher flip D B).eval =
        (orientDistinguisher flip (fun P => adv (encodeRLWEBatch P)) B).eval := fun B => by
      cases flip <;> simp [orientDistinguisher, hD]
    rw [PMF.map_id, show idealTrial rep = _ from rlweS2DTrial_eval_congr ζ hprim _ _ hD' _ _ _ _]
    dsimp only [progTrial]
    rw [decodeRLWEBatchResidues_encodeRLWEBatch]
    dsimp only
    rw [slice_list_ofFn_rlweBlock (fun idx => polyResidues (P idx).mask.coeffs) j g rep,
      slice_list_ofFn_rlweBlock (fun idx => polyResidues (P idx).body.coeffs) j g rep]
    have hct := closeTo_rlweS2DTrial_word ζ hprim i₀ hk (g : ZMod q) flip width adv
      fun t => P (rlweBlockEquiv (2 ^ m) q N n_samp (j, g, rep, t))
    rw [ZMod.val_natCast_of_lt g.isLt] at hct
    exact closeTo_congr rfl rfl (by
      push_cast
      rfl) hct
  have hcnt := (closeTo_mapM_range_map N idealTrial (fun _ b => b) progTrial hrep).map
    fun results => (results.filter fun b => b).length
  refine closeTo_congr ?_ ?_ rfl hcnt
  · rw [PMF.map_comp]
    congr 1
    funext res
    exact (filter_true_length_eq_trueCount res).symm
  · dsimp only [rlweS2DGuessWord, progTrial, k]
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl

private theorem closeTo_rlweS2DSolverWithAdvice_slot {m q : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (n_samp N width : ℕ)
    (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (adv : List Bool → ProbComp Bool)
    (hD : ∀ B : Fin n_samp → Ciphertext (2 ^ m) q,
      (D B).eval = (adv (encodeRLWEBatch B)).eval)
    (i₀ : Fin (2 ^ m)) (flip : Bool)
    (P : Fin (rlweS2DSamples (2 ^ m) q N n_samp) → Ciphertext (2 ^ m) q)
    (j : Fin (2 ^ m)) :
    CloseTo
      (((PMF.pi fun g : Fin q => PMF.pi fun rep : Fin N =>
        ProbComp.eval (rlweS2DTrial ζ hprim (orientDistinguisher flip D) i₀
          (findGaloisK (2 ^ m) i₀.val j.val) (findGaloisK_spec m i₀ j).1 (g : ZMod q)
          (fun t => P (rlweBlockEquiv (2 ^ m) q N n_samp (j, g, rep, t))))).map
        fun countsFn =>
          ((maxCountGuess q (List.ofFn fun g : Fin q => PrimeLWE.trueCount (countsFn g)) : ℕ) :
            ZMod q)).map ZMod.val)
      (rlweS2DSlotWord (2 ^ m) q ζ.val i₀.val flip width n_samp N adv
        (decodeRLWEBatchResidues (rlweS2DSamples (2 ^ m) q N n_samp) (2 ^ m) (encodeRLWEBatch P))
        j.val).eval
      ((q : ENNReal) * ((N : ENNReal) *
        (((2 ^ m + n_samp + n_samp * 2 ^ m : ℕ) : ENNReal) * ((q : ENNReal) / 2 ^ width)))) := by
  have hm := (closeTo_mapM_range_map q
    (fun g : Fin q => PMF.pi fun rep : Fin N =>
      ProbComp.eval (rlweS2DTrial ζ hprim (orientDistinguisher flip D) i₀
        (findGaloisK (2 ^ m) i₀.val j.val) (findGaloisK_spec m i₀ j).1 (g : ZMod q)
        (fun t => P (rlweBlockEquiv (2 ^ m) q N n_samp (j, g, rep, t)))))
    (fun _ => PrimeLWE.trueCount)
    (rlweS2DGuessWord (2 ^ m) q ζ.val i₀.val flip width n_samp N adv
      (decodeRLWEBatchResidues (rlweS2DSamples (2 ^ m) q N n_samp) (2 ^ m) (encodeRLWEBatch P))
      j.val)
    fun g => closeTo_rlweS2DSolverWithAdvice_inner ζ hprim n_samp N width D adv hD i₀ flip P j g
    ).map (maxCountGuess q)
  refine closeTo_congr ?_ ?_ rfl hm
  · simp only [PMF.map_comp, Function.comp_def]
    congr 1
    funext countsFn
    exact ZMod.val_natCast_of_lt (maxCountGuess_lt (Fact.out : Nat.Prime q).pos _)
  · dsimp only [rlweS2DSlotWord]
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl

private theorem closeTo_rlweS2DSolverWithAdvice_word {m q : ℕ} [Fact q.Prime] (ζ : ZMod q)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (n_samp N width : ℕ)
    (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (adv : List Bool → ProbComp Bool)
    (hD : ∀ B : Fin n_samp → Ciphertext (2 ^ m) q,
      (D B).eval = (adv (encodeRLWEBatch B)).eval)
    (i₀ : Fin (2 ^ m)) (flip : Bool)
    (P : Fin (rlweS2DSamples (2 ^ m) q N n_samp) → Ciphertext (2 ^ m) q) :
    CloseTo
      ((ProbComp.eval (rlweS2DSolver (N := N) ζ hprim (orientDistinguisher flip D) i₀ P)).map
        fun s => PrimeLWE.encZModVec (2 ^ m) q s.coeffs)
      (rlweS2DSolverWithAdviceWord (2 ^ m) q ζ.val n_samp N width adv i₀.val flip
        (encodeRLWEBatch P)).eval
      (((2 ^ m * q * N * (2 ^ m + n_samp + n_samp * 2 ^ m) : ℕ) : ENNReal) *
        ((q : ENNReal) / 2 ^ width)) := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hpow := hprim.pow_eq_one
    have hne := hprim.pow_ne_one_of_pos_of_lt (by norm_num) (by
      have := Nat.one_le_two_pow (n := m)
      omega : 1 < 2 * 2 ^ m)
    have h2 : ζ.val = 0 ∨ ζ.val = 1 := by
      have := ZMod.val_lt ζ
      omega
    have hval := (ZMod.natCast_zmod_val ζ).symm
    rcases h2 with h | h <;> rw [h] at hval
    · rw [hval, Nat.cast_zero, zero_pow (by positivity)] at hpow
      exact zero_ne_one hpow
    · rw [hval, Nat.cast_one, one_pow] at hne
      exact hne rfl
  have hfin := (closeTo_mapM_range_map (2 ^ m)
    (fun j => (PMF.pi fun g : Fin q => PMF.pi fun rep : Fin N =>
      ProbComp.eval (rlweS2DTrial ζ hprim (orientDistinguisher flip D) i₀
        (findGaloisK (2 ^ m) i₀.val j.val) (findGaloisK_spec m i₀ j).1 (g : ZMod q)
        (fun t => P (rlweBlockEquiv (2 ^ m) q N n_samp (j, g, rep, t))))).map
      fun countsFn =>
        ((maxCountGuess q (List.ofFn fun g : Fin q => PrimeLWE.trueCount (countsFn g)) : ℕ) :
          ZMod q))
    (fun _ => ZMod.val)
    (rlweS2DSlotWord (2 ^ m) q ζ.val i₀.val flip width n_samp N adv
      (decodeRLWEBatchResidues (rlweS2DSamples (2 ^ m) q N n_samp) (2 ^ m) (encodeRLWEBatch P)))
    fun j => closeTo_rlweS2DSolverWithAdvice_slot ζ hprim n_samp N width D adv hD i₀ flip P j
    ).map
    fun sHat => encList encIntBin ((negacyclicInvEvalResidues (2 ^ m) q ζ.val sHat).map Nat.cast)
  refine closeTo_congr ?_ ?_ ?_ hfin
  · rw [eval_rlweS2DSolver, PMF.map_comp, PMF.map_comp]
    congr 1
    funext y
    change PrimeLWE.encZModVec (2 ^ m) q (negacyclicInvEval ζ y).coeffs =
      encList encIntBin ((negacyclicInvEvalResidues (2 ^ m) q ζ.val
        (List.ofFn fun j => (y j).val)).map Nat.cast)
    rw [negacyclicInvEvalResidues_eq hq2, encList_polyResidues_eq_encZModVec]
  · dsimp only [rlweS2DSolverWithAdviceWord]
    rw [ProbComp.eval_bind]
    simp only [ProbComp.eval_pure]
    rfl
  · simp only [← mul_assoc, ← Nat.cast_mul]

private theorem word_solver_advice_term_le {m q n_samp N width : ℕ}
    (adv : List Bool → ProbComp Bool) (i₀ : Fin (2 ^ m)) (flip : Bool)
    (P : Fin (rlweS2DSamples (2 ^ m) q N n_samp) → Ciphertext (2 ^ m) q) (target : List Bool) :
    ((ProbComp.sampleModNat width (2 ^ m)).eval i₀.val) * (1 / 2 : ENNReal) *
      ((rlweS2DSolverWithAdviceWord (2 ^ m) q (findNegacyclicRoot (2 ^ m) q) n_samp N width adv
        i₀.val flip (encodeRLWEBatch P)).eval target) ≤
      (reduceRLWESearchToDecisionWord (2 ^ m) q n_samp N width adv (encodeRLWEBatch P)).eval
        target := by
  unfold reduceRLWESearchToDecisionWord
  rw [ProbComp.sampleModIndex_eq_sampleModNat width (Nat.two_pow_pos m)]
  simp only [ProbComp.eval_bind, PMF.bind_apply, ProbComp.eval_uniform]
  refine le_trans ?_ (le_tsum _ i₀.val)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_tsum _ flip)) zero_le
  simp [PMF.uniformOfFintype_apply, Fintype.card_bool]

private theorem word_solver_succ_ge_of_advice {m q n_samp N width : ℕ} [Fact q.Prime]
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (adv : List Bool → ProbComp Bool)
    (i₀ : Fin (2 ^ m)) (flip : Bool) :
    ((ProbComp.sampleModNat width (2 ^ m)).eval i₀.val).toReal * (1 / 2 : ℝ) *
      (∑ s : Negacyclic (ZMod q) (2 ^ m),
        ((PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m)) s).toReal *
          (((rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind fun P =>
            (rlweS2DSolverWithAdviceWord (2 ^ m) q (findNegacyclicRoot (2 ^ m) q) n_samp N width
              adv i₀.val flip (encodeRLWEBatch P)).eval)
            (PrimeLWE.encZModVec (2 ^ m) q s.coeffs)).toReal)) ≤
      (Game.succProbability
        (rlweSearchGame (2 ^ m) (rlweS2DSamples (2 ^ m) q N n_samp) q χ
          (reduceRLWESearchToDecisionWord (2 ^ m) q n_samp N width adv)) : ℝ) := by
  have henn :
      ((ProbComp.sampleModNat width (2 ^ m)).eval i₀.val) * (1 / 2 : ENNReal) *
        (∑ s : Negacyclic (ZMod q) (2 ^ m),
          PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m)) s *
            ((rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind fun P =>
              (rlweS2DSolverWithAdviceWord (2 ^ m) q (findNegacyclicRoot (2 ^ m) q) n_samp N width
                adv i₀.val flip (encodeRLWEBatch P)).eval)
              (PrimeLWE.encZModVec (2 ^ m) q s.coeffs)) ≤
      rlweSearchGame (2 ^ m) (rlweS2DSamples (2 ^ m) q N n_samp) q χ
        (reduceRLWESearchToDecisionWord (2 ^ m) q n_samp N width adv) true := by
    dsimp only [rlweSearchGame, bind]
    rw [PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [mul_left_comm _ (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m)) s)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [PMF.bind_apply, tsum_fintype, PMF.bind_apply, tsum_fintype, Finset.mul_sum]
    refine Finset.sum_le_sum fun P _ => ?_
    rw [mul_left_comm _ (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s P)]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    simpa [PMF.bind_apply, bind, pure, tsum_ite_eq] using
      word_solver_advice_term_le adv i₀ flip P (PrimeLWE.encZModVec (2 ^ m) q s.coeffs)
  rw [Game.coe_succProbability]
  ennreal_to_real at henn
  exact henn

private theorem rlwe_searchToDecision_word_advice_win {m q n_samp : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (hχ : IsGaloisInvariant χ)
    (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (adv : List Bool → ProbComp Bool)
    (hD : ∀ B : Fin n_samp → Ciphertext (2 ^ m) q,
      (D B).eval = (adv (encodeRLWEBatch B)).eval)
    (i₀ : Fin (2 ^ m)) (flip : Bool) {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (hgap : δ ≤
      Pr[(rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind
        fun B => (orientDistinguisher flip D B).eval] -
      Pr[(rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind
        fun B => (orientDistinguisher flip D B).eval])
    (N width : ℕ) (s : Negacyclic (ZMod q) (2 ^ m)) :
    1 - 2 * (2 ^ m : ℝ) * q * Real.exp (-↑N * δ ^ 2 / 2) -
        ((2 ^ m * q * N * (2 ^ m + n_samp + n_samp * 2 ^ m) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) ≤
      (((rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind fun P =>
        (rlweS2DSolverWithAdviceWord (2 ^ m) q ζ.val n_samp N width adv i₀.val flip
          (encodeRLWEBatch P)).eval) (PrimeLWE.encZModVec (2 ^ m) q s.coeffs)).toReal := by
  let TV : ENNReal :=
    ((2 ^ m * q * N * (2 ^ m + n_samp + n_samp * 2 ^ m) : ℕ) : ENNReal) *
      ((q : ENNReal) / 2 ^ width)
  have hTV_real : TV.toReal =
      ((2 ^ m * q * N * (2 ^ m + n_samp + n_samp * 2 ^ m) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) := by
    dsimp only [TV]
    ennreal_to_real
  let exactS := (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind fun P =>
    ProbComp.eval (rlweS2DSolver (N := N) ζ hprim (orientDistinguisher flip D) i₀ P)
  let wordS := (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind fun P =>
    (rlweS2DSolverWithAdviceWord (2 ^ m) q ζ.val n_samp N width adv i₀.val flip
      (encodeRLWEBatch P)).eval
  have hct : CloseTo (exactS.map fun s' => PrimeLWE.encZModVec (2 ^ m) q s'.coeffs) wordS
      (ENNReal.ofReal TV.toReal) := by
    rw [ENNReal.ofReal_toReal (by
      dsimp only [TV]
      finiteness), PMF.map_bind]
    exact CloseTo.bind_right _ fun P _ =>
      closeTo_rlweS2DSolverWithAdvice_word ζ hprim n_samp N width D adv hD i₀ flip P
  have hdiff := CloseTo.abs_toReal_sub_le ENNReal.toReal_nonneg hct
    {PrimeLWE.encZModVec (2 ^ m) q s.coeffs}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
    PMF.map_apply_of_injective _ (fun _ _ h =>
      Negacyclic.ext ((PrimeLWE.encZModVec (2 ^ m) q).injective h))] at hdiff
  have hcompl := PMF.toOuterMeasure_toReal_add_compl exactS {s}
  rw [PMF.toOuterMeasure_apply_singleton, show ({s} : Set (Negacyclic (ZMod q) (2 ^ m)))ᶜ =
    {s' | s' ≠ s} by
      ext x
      simp [ne_comm]] at hcompl
  have hne := rlweS2DSolver_ne_le N ζ hprim hχ (orientDistinguisher flip D) i₀ s hδ_nonneg hgap
  linarith [(abs_le.mp hdiff).2]

/-- Concrete advice-free word-level RLWE search-to-decision reduction step: given any
distinguisher `D` with advantage `ε ≥ 0` realized on `encodeRLWEBatch` by `adv`, the uniform
strict-PPT reduction `reduceRLWESearchToDecisionWord` recovers a uniform secret `s` in
`rlweSearchGame` with success probability at least
`(1 / (2 * 2 ^ m)) * (1 - 2 * 2 ^ m * q * exp (-N * (ε / 2 ^ m) ^ 2 / 2) - TV) -`
`1 / (2 * 2 ^ width)`. -/
theorem rlwe_searchToDecision_word_concrete {m q n_samp : ℕ} [Fact q.Prime]
    (hsplit : 2 * 2 ^ m ∣ q - 1) (χ : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (hχ : IsGaloisInvariant χ)
    (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (adv : List Bool → ProbComp Bool)
    (hD : ∀ B : Fin n_samp → Ciphertext (2 ^ m) q,
      (D B).eval = (adv (encodeRLWEBatch B)).eval)
    {ε : ℝ} (hε_nonneg : 0 ≤ ε) (hε : ε ≤ ↑(rlweDecisionAdvantage n_samp χ D))
    (N width : ℕ) :
    (1 / (2 * (2 ^ m : ℝ))) *
        (1 - 2 * (2 ^ m : ℝ) * q * Real.exp (-↑N * (ε / 2 ^ m) ^ 2 / 2) -
          ((2 ^ m * q * N * (2 ^ m + n_samp + n_samp * 2 ^ m) : ℕ) : ℝ) *
            ((q : ℝ) / 2 ^ width)) -
      1 / (2 * (2 ^ width : ℝ)) ≤
      (Game.succProbability
        (rlweSearchGame (2 ^ m) (rlweS2DSamples (2 ^ m) q N n_samp) q χ
          (reduceRLWESearchToDecisionWord (2 ^ m) q n_samp N width adv)) : ℝ) := by
  obtain ⟨hζ_lt, hprim⟩ := findNegacyclicRoot_spec (m := m) (q := q) hsplit
  let ζ : ZMod q := (findNegacyclicRoot (2 ^ m) q : ZMod q)
  obtain ⟨i₀, flip, hgap⟩ := exists_rlweHybrid_gap ζ hprim χ D hε
  let p_win := ∑ s : Negacyclic (ZMod q) (2 ^ m),
    (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m)) s).toReal *
      (((rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind fun P =>
        (rlweS2DSolverWithAdviceWord (2 ^ m) q (findNegacyclicRoot (2 ^ m) q) n_samp N width
          adv i₀.val flip (encodeRLWEBatch P)).eval)
        (PrimeLWE.encZModVec (2 ^ m) q s.coeffs)).toReal
  have hp_nonneg : 0 ≤ p_win :=
    PMF.sum_toReal_mul_nonneg (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m)))
      fun _ _ => ENNReal.toReal_nonneg
  have hp_le_one : p_win ≤ 1 :=
    PMF.sum_toReal_mul_le_of_support (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m)))
      fun s _ => PMF.toReal_apply_le_one _ _
  have hp_ge : 1 - 2 * (2 ^ m : ℝ) * q * Real.exp (-↑N * (ε / 2 ^ m) ^ 2 / 2) -
      ((2 ^ m * q * N * (2 ^ m + n_samp + n_samp * 2 ^ m) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) ≤
      p_win := by
    dsimp only [p_win]
    refine PMF.le_sum_toReal_mul_of_support (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m)))
      fun s _ => ?_
    have hwin := rlwe_searchToDecision_word_advice_win ζ hprim χ hχ D adv hD i₀ flip
      (div_nonneg hε_nonneg (by positivity)) hgap N width s
    rw [ZMod.val_natCast_of_lt hζ_lt] at hwin
    exact hwin
  have hcoin : 1 / (2 * (2 ^ m : ℝ)) - 1 / (2 * (2 ^ width : ℝ)) ≤
      ((ProbComp.sampleModNat width (2 ^ m)).eval i₀.val).toReal * (1 / 2 : ℝ) := by
    have hmod := ProbComp.le_eval_sampleModNat_toReal (w := width) i₀.isLt
    calc 1 / (2 * (2 ^ m : ℝ)) - 1 / (2 * (2 ^ width : ℝ))
        = (1 - (2 ^ m : ℝ) / 2 ^ width) * ((2 ^ m : ℝ))⁻¹ * (1 / 2) := by
          have hm : (2 ^ m : ℝ) ≠ 0 := by positivity
          field_simp
      _ ≤ ((ProbComp.sampleModNat width (2 ^ m)).eval i₀.val).toReal * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (by simpa using hmod) (by norm_num)
  have h1 := mul_le_mul_of_nonneg_right hcoin hp_nonneg
  have h2 := mul_le_mul_of_nonneg_left hp_le_one
    (by positivity : (0 : ℝ) ≤ 1 / (2 * (2 ^ width : ℝ)))
  have h3 := mul_le_mul_of_nonneg_left hp_ge (by positivity : (0 : ℝ) ≤ 1 / (2 * (2 ^ m : ℝ)))
  have hprod : (1 / (2 * (2 ^ m : ℝ))) *
        (1 - 2 * (2 ^ m : ℝ) * q * Real.exp (-↑N * (ε / 2 ^ m) ^ 2 / 2) -
          ((2 ^ m * q * N * (2 ^ m + n_samp + n_samp * 2 ^ m) : ℕ) : ℝ) *
            ((q : ℝ) / 2 ^ width)) -
      1 / (2 * (2 ^ width : ℝ)) ≤
      ((ProbComp.sampleModNat width (2 ^ m)).eval i₀.val).toReal * (1 / 2 : ℝ) * p_win := by
    nlinarith [sub_mul (1 / (2 * (2 ^ m : ℝ))) (1 / (2 * (2 ^ width : ℝ))) p_win]
  exact hprod.trans (word_solver_succ_ge_of_advice χ adv i₀ flip)

private theorem poly_bound_width_ineq (a b c d e : ℕ) :
    8 * (a * b * c * d * e) ≤ 2 ^ (4 + a + b + c + d + e) := by
  have hpow : ∀ x : ℕ, x ≤ 2 ^ x := fun x => (Nat.lt_two_pow_self (n := x)).le
  calc 8 * (a * b * c * d * e)
      ≤ 2 ^ 4 * (2 ^ a * 2 ^ b * 2 ^ c * 2 ^ d * 2 ^ e) := by
        refine Nat.mul_le_mul (by norm_num) ?_
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (hpow a) (hpow b)) (hpow c)) (hpow d)) (hpow e)
    _ = 2 ^ (4 + a + b + c + d + e) := by
      simp only [Nat.pow_add]
      ring

private theorem exp_neg_poly_bound {d q N k κ : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hN : 32 * d ^ 3 * q * (κ + 1) ^ (2 * k) ≤ N) :
    let ε : ℝ := 1 / ((κ : ℝ) + 1) ^ k
    2 * (d : ℝ) * q * Real.exp (-↑N * (ε / d) ^ 2 / 2) ≤ 1 / 8 := by
  intro ε
  let x : ℝ := ↑N * (ε / d) ^ 2 / 2
  have hx_ge : 16 * (d : ℝ) * q ≤ x := by
    have hN_real : (32 * (d : ℝ) ^ 3 * q * ((κ : ℝ) + 1) ^ (2 * k)) ≤ N := by exact_mod_cast hN
    have hpow2 : ((κ : ℝ) + 1) ^ (2 * k) = (((κ : ℝ) + 1) ^ k) ^ 2 := by rw [mul_comm, pow_mul]
    rw [show 16 * (d : ℝ) * q =
        (32 * (d : ℝ) ^ 3 * q * ((κ : ℝ) + 1) ^ (2 * k)) * (ε / d) ^ 2 / 2 by
      dsimp only [ε]
      rw [hpow2]
      field_simp
      ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hN_real (sq_nonneg _)) (by norm_num)
  have hexp : Real.exp (-x) ≤ 1 / (16 * (d : ℝ) * q) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
  rw [show -↑N * (ε / d) ^ 2 / 2 = -x from by
    dsimp only [x]
    ring]
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by
    field_simp
    ring)

private theorem decisionModuleLWE_succ_lower_of_poly_adv {m q n_samp : ℕ → ℕ}
    [∀ κ, Fact (q κ).Prime]
    (hsplit : ∀ κ, 2 * 2 ^ m κ ∣ q κ - 1)
    (χ : ∀ κ, PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (hχ : ∀ κ, IsGaloisInvariant (χ κ))
    (adv : ℕ → List Bool → ProbComp Bool)
    {k κ : ℕ}
    (hpoly_le : (1 : ℝ) / ((κ : ℝ) + 1) ^ k ≤
      ((distinguishingGame (ModuleLWE.realEnsemble n_samp (fun _ => 1) (fun κ => 2 ^ m κ) q
          (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
          (fun κ => PMF.pi fun _ : Fin (n_samp κ) => (χ κ).map Negacyclic.coeffs) κ)
          (adv κ)).advantage
        (distinguishingGame
          (ModuleLWE.uniformEnsemble n_samp (fun _ => 1) (fun κ => 2 ^ m κ) q κ)
          (adv κ)) : ℝ)) :
    let N := 32 * (2 ^ m κ) ^ 3 * q κ * (κ + 1) ^ (2 * k) + 1
    let width := 4 + 2 ^ m κ + q κ + N + (2 ^ m κ + n_samp κ + n_samp κ * 2 ^ m κ) + q κ + 2 ^ m κ
    1 / (4 * (2 ^ m κ : ℝ)) ≤
      (Game.succProbability (rlweSearchGame (2 ^ m κ) (rlweS2DSamples (2 ^ m κ) (q κ) N (n_samp κ))
        (q κ) (χ κ) (reduceRLWESearchToDecisionWord (2 ^ m κ) (q κ) (n_samp κ) N width
          (adv κ))) : ℝ) := by
  intro N width
  let D : (Fin (n_samp κ) → Ciphertext (2 ^ m κ) (q κ)) → ProbComp Bool :=
    fun B => adv κ (encodeRLWEBatch B)
  have hadv_eq : ((distinguishingGame (ModuleLWE.realEnsemble n_samp (fun _ => 1)
        (fun κ => 2 ^ m κ) q
        (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
        (fun κ => PMF.pi fun _ : Fin (n_samp κ) => (χ κ).map Negacyclic.coeffs) κ)
        (adv κ)).advantage
      (distinguishingGame
        (ModuleLWE.uniformEnsemble n_samp (fun _ => 1) (fun κ => 2 ^ m κ) q κ)
        (adv κ)) : ℝ) = ↑(rlweDecisionAdvantage (n_samp κ) (χ κ) D) := by
    have hof : ModuleLWE.Distinguisher.ofWords (m := n_samp) (d := fun _ => 1)
        (n := fun κ => 2 ^ m κ) (q := q) adv κ =
        fun A b => D (rlweBatchEquivModuleLWE (A, b)) := funext₂ fun A b => by
      dsimp only [ModuleLWE.Distinguisher.ofWords, D, encodeRLWEBatch]
      rw [rlweBatchEquivModuleLWE.symm_apply_apply]
    rw [ModuleLWE.distinguishingGame_realEnsemble, ModuleLWE.distinguishingGame_uniformEnsemble,
      hof]
    exact congrArg NNReal.toReal (rlweDecisionAdvantage_eq_moduleLWE (χ κ) D).symm
  have hconc := rlwe_searchToDecision_word_concrete (hsplit κ) (χ κ) (hχ κ) D (adv κ)
    (fun _ => rfl) (by positivity) (hadv_eq ▸ hpoly_le) N width
  have hfail : 2 * (2 ^ m κ : ℝ) * q κ *
      Real.exp (-↑N * ((1 / ((κ : ℝ) + 1) ^ k) / 2 ^ m κ) ^ 2 / 2) ≤ 1 / 8 := by
    simpa [N] using exp_neg_poly_bound (Nat.two_pow_pos (m κ))
      (Fact.out : Nat.Prime (q κ)).pos (Nat.le_add_right _ 1)
  have hTV : ((2 ^ m κ * q κ * N * (2 ^ m κ + n_samp κ + n_samp κ * 2 ^ m κ) : ℕ) : ℝ) *
      ((q κ : ℝ) / 2 ^ width) ≤ 1 / 8 := by
    have hnat : 8 * (2 ^ m κ * q κ * N * (2 ^ m κ + n_samp κ + n_samp κ * 2 ^ m κ) * q κ) ≤
        2 ^ width := (poly_bound_width_ineq (2 ^ m κ) (q κ) N
          (2 ^ m κ + n_samp κ + n_samp κ * 2 ^ m κ) (q κ)).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    cast_nlinarith [hnat]
  have hw2 : 1 / (2 * (2 ^ width : ℝ)) ≤ 1 / (16 * (2 ^ m κ : ℝ)) := by
    have hm_le : 8 * 2 ^ m κ ≤ 2 ^ width :=
      (Nat.mul_le_mul le_rfl Nat.lt_two_pow_self.le).trans
        ((by rw [Nat.pow_add] : 2 ^ 3 * 2 ^ (2 ^ m κ) = 2 ^ (3 + 2 ^ m κ)).symm ▸
          Nat.pow_le_pow_right (by norm_num) (by
            dsimp only [width]
            simp only [add_assoc]
            exact (Nat.add_le_add_right (by norm_num : 3 ≤ 4) (2 ^ m κ)).trans
              (Nat.add_le_add_left (Nat.le_add_right _ _) 4)))
    exact one_div_le_one_div_of_le (by positivity) (by cast_nlinarith [hm_le])
  have hinner : (1 : ℝ) / (2 * 2 ^ m κ) * (1 - 1 / 8 - 1 / 8) ≤
      (1 / (2 * 2 ^ m κ)) * (1 - 2 * (2 ^ m κ : ℝ) * q κ *
        Real.exp (-↑N * ((1 / ((κ : ℝ) + 1) ^ k) / 2 ^ m κ) ^ 2 / 2) -
        ((2 ^ m κ * q κ * N * (2 ^ m κ + n_samp κ + n_samp κ * 2 ^ m κ) : ℕ) : ℝ) *
          ((q κ : ℝ) / 2 ^ width)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have harith : (1 : ℝ) / (4 * 2 ^ m κ) ≤
      1 / (2 * 2 ^ m κ) * (1 - 1 / 8 - 1 / 8) - 1 / (16 * 2 ^ m κ) := by
    have hm_pos : (0 : ℝ) < 2 ^ m κ := by positivity
    field_simp
    norm_num
  linarith

/-- Intermediate step toward `[LyubashevskyPeikertRegev2010]` and `[LyubashevskyPeikertRegev2013]`
(metadata-only references; primary PDFs were not inspected locally, and no `CslibFrontierResults/`
entry is claimed, leaving general cyclotomics and standard-assumption endpoints open under `#13743`
and `#5293`).

For power-of-two dimension `2 ^ m κ`, prime completely-splitting moduli `2 * 2 ^ m κ ∣ q κ - 1`,
Galois-invariant noise `χ κ`, unary polynomial-time schedules `2 ^ m`, `q`, `n_samp`, and uniform
classical strict-PPT adversaries, if the **novel** `RLWE.SearchRLWE` assumption holds across every
unary polynomial-time sample schedule `M`, then rank-`1` `DecisionModuleLWE` holds for uniform
secrets and coefficientwise noise `(χ κ).map Negacyclic.coeffs`. -/
theorem decisionModuleLWE_of_searchRLWE {m q n_samp : ℕ → ℕ} [∀ κ, Fact (q κ).Prime]
    (hsplit : ∀ κ, 2 * 2 ^ m κ ∣ q κ - 1)
    (χ : ∀ κ, PMF (Negacyclic (ZMod (q κ)) (2 ^ m κ)))
    (hχ : ∀ κ, IsGaloisInvariant (χ κ))
    (hm_pow : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hn : ComputableInPolyTime n_samp encUnary encUnary)
    (hsearch : ∀ M, ComputableInPolyTime M encUnary encUnary →
      SearchRLWE (fun κ => 2 ^ m κ) M q χ) :
    DecisionModuleLWE n_samp (fun _ => 1) (fun κ => 2 ^ m κ) q fun κ =>
      (χ κ).map Negacyclic.coeffs := by
  by_contra hnot
  rw [decisionModuleLWE_iff_decisionModuleLWEWith, decisionModuleLWEWith_iff_encoded] at hnot
  unfold ComputationallyIndistinguishable Game.Indistinguishable at hnot
  push Not at hnot
  obtain ⟨adv, hadv, hnot_neg⟩ := hnot
  rw [negligible_iff_eventually_le_inv_pow] at hnot_neg
  push Not at hnot_neg
  obtain ⟨k, hfreq⟩ := hnot_neg
  let N : ℕ → ℕ := fun κ => 32 * (2 ^ m κ) ^ 3 * q κ * (κ + 1) ^ (2 * k) + 1
  let width : ℕ → ℕ :=
    fun κ => 4 + 2 ^ m κ + q κ + N κ + (2 ^ m κ + n_samp κ + n_samp κ * 2 ^ m κ) + q κ + 2 ^ m κ
  let M : ℕ → ℕ := fun κ => rlweS2DSamples (2 ^ m κ) (q κ) (N κ) (n_samp κ)
  have hN_poly : ComputableInPolyTime N encUnary encUnary := by
    dsimp only [N]
    realize_ppt
  have hw_poly : ComputableInPolyTime width encUnary encUnary := by
    dsimp only [width]
    realize_ppt
  have hM_poly : ComputableInPolyTime M encUnary encUnary := by
    dsimp only [M, rlweS2DSamples]
    realize_ppt
  let solver : ℕ → List Bool → ProbComp (List Bool) :=
    fun κ => reduceRLWESearchToDecisionWord (2 ^ m κ) (q κ) (n_samp κ) (N κ) (width κ) (adv κ)
  have hnegl := hsearch M hM_poly solver
    (isPPT_reduceRLWESearchToDecisionWord hadv hm_pow hq hn hN_poly hw_poly)
  let p_search : ℕ → ℕ := fun κ => 4 * 2 ^ m κ + 1
  have hp_poly : PolynomiallyBounded p_search :=
    ComputableInPolyTime.polynomiallyBounded (by
      dsimp only [p_search]
      realize_ppt)
  have hev := Negligible.eventually_le_inv_polynomial hnegl hp_poly (fun κ => by simp [p_search])
  obtain ⟨κ, hlt_pow, hsucc_le, hκ1⟩ :=
    (hfreq.and_eventually (hev.and (Filter.eventually_ge_atTop 1))).exists
  have hpoly_le : (1 : ℝ) / ((κ : ℝ) + 1) ^ k ≤
      ((distinguishingGame (ModuleLWE.realEnsemble n_samp (fun _ => 1) (fun κ => 2 ^ m κ) q
          (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
          (fun κ => PMF.pi fun _ : Fin (n_samp κ) => (χ κ).map Negacyclic.coeffs) κ)
          (adv κ)).advantage
        (distinguishingGame
          (ModuleLWE.uniformEnsemble n_samp (fun _ => 1) (fun κ => 2 ^ m κ) q κ)
          (adv κ)) : ℝ) := by
    have hlt_real : (1 : ℝ) / (κ : ℝ) ^ k <
        ((distinguishingGame (ModuleLWE.realEnsemble n_samp (fun _ => 1) (fun κ => 2 ^ m κ) q
            (fun κ => PMF.uniformOfFintype (Fin 1 → Fin (2 ^ m κ) → ZMod (q κ)))
            (fun κ => PMF.pi fun _ : Fin (n_samp κ) => (χ κ).map Negacyclic.coeffs) κ)
            (adv κ)).advantage
          (distinguishingGame
            (ModuleLWE.uniformEnsemble n_samp (fun _ => 1) (fun κ => 2 ^ m κ) q κ)
            (adv κ)) : ℝ) := by
      simpa using NNReal.coe_lt_coe.mpr hlt_pow
    have hκ_pos : (0 : ℝ) < κ := by exact_mod_cast hκ1
    exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) k)).trans hlt_real.le
  have hlower := decisionModuleLWE_succ_lower_of_poly_adv hsplit χ hχ adv hpoly_le
  have hupper : (Game.succProbability (rlweSearchGame (2 ^ m κ) (M κ) (q κ) (χ κ) (solver κ)) : ℝ) ≤
      1 / (4 * (2 ^ m κ : ℝ) + 1) := by simpa [p_search] using hsucc_le
  have hlt : (1 : ℝ) / (4 * (2 ^ m κ : ℝ) + 1) < 1 / (4 * (2 ^ m κ : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

end Cslib.Crypto.RLWE
