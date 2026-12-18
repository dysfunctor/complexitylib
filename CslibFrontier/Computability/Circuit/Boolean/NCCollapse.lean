/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
public import CslibFrontier.Computability.Circuit.Boolean.DepthClasses
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.PH
public import CslibFrontier.Computability.Complexity.Classes.Space
public import Mathlib.Data.Nat.NthRoot.Defs
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.Boolean.WeightedThresholdNC
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.EXPEqMA
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.PSPACEinMA
import CslibFrontier.Computability.Complexity.Classes.Padding.NondeterministicExponential
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import CslibFrontier.Tactic.CircuitBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-uniform `NC/poly` and fixed-level collapse consequences

`NCPoly` is the canonical non-uniform polylogarithmic-depth class `⋃ i, NC i`, equal to the unions
of the `AC`, `TC`, and arbitrary real-weight `WeightedThreshold` polylogarithmic-depth hierarchies
(`NCPoly_eq_iUnion_AC`, `NCPoly_eq_iUnion_TC`, `NCPoly_eq_iUnion_weightedThreshold`) and contained
in `P/poly` (`NCPoly_subset_PPoly`).

Hardwiring the framed De Morgan circuit prefix `evalPrefix C` into a De Morgan circuit family for
`circuitEvalLanguage ∈ P` (`UniversalSimulation.lean`) via `substituteCircuit` and `prependInputs`
(`2` constant gates, depth `+ 1`) proves that **`circuitEvalLanguage ∈ NC k₀` collapses `P/poly`
and `NC/poly` down to the single fixed level `NC k₀`** (`PPoly_eq_NC_of_circuitEvalLanguage_mem_NC`,
valid for every `k₀ : ℕ`, including `k₀ = 0`). In particular, `P ⊆ NC/poly ↔ P/poly = NC/poly`
(`P_subset_NCPoly_iff_PPoly_eq_NCPoly`).

Combining this fixed-level circuit collapse with `PSPACE ⊆ P/poly → PSPACE = MA`,
`EXP ⊆ P/poly → EXP = MA`, and Impagliazzo–Kabanets–Wigderson (`NEXP ⊆ P/poly → NEXP = EXP = MA`)
via `EasyWitness` yields the joint uniform and fixed-level circuit collapses under
`PSPACE ⊆ NC/poly`, `EXP ⊆ NC/poly`, and `NEXP ⊆ NC/poly`.

## Main definitions

* `Cslib.Circuits.Boolean.NCPoly`: non-uniform `NC/poly = ⋃ i, NC i`.

## Main results

* `Cslib.Circuits.Boolean.NCPoly_subset_PPoly`, `Cslib.Circuits.Boolean.NCPoly_eq_iUnion_TC`,
  `Cslib.Circuits.Boolean.NCPoly_eq_iUnion_weightedThreshold`: polylogarithmic-depth hierarchy
  equalities and containment in `P/poly`.
* `Cslib.Circuits.Boolean.PPoly_eq_NC_of_circuitEvalLanguage_mem_NC`,
  `Cslib.Circuits.Boolean.exists_PPoly_eq_NC_of_P_subset_NCPoly`,
  `Cslib.Circuits.Boolean.P_subset_NCPoly_iff_PPoly_eq_NCPoly`: fixed-level `P/poly = NC k₀`
  collapse and `P ⊆ NC/poly ↔ P/poly = NC/poly`.
* `Cslib.Circuits.Boolean.PSPACE_collapse_of_PSPACE_subset_NCPoly`,
  `Cslib.Circuits.Boolean.EXP_collapse_of_EXP_subset_NCPoly`,
  `Cslib.Circuits.Boolean.NEXP_collapse_of_NEXP_subset_NCPoly`: simultaneous fixed-level `NC k₀`
  and Merlin–Arthur / PH collapses for `PSPACE`, `EXP`, and `NEXP`.
* `Cslib.Circuits.Boolean.NEXP_subset_PPoly_of_NTIME_two_pow_nthRoot_subset_PPoly`,
  `Cslib.Circuits.Boolean.NEXP_subset_NC_of_NTIME_two_pow_nthRoot_subset_NC`:
  polynomial padding transfers from `NTIME (2 ^ Nat.nthRoot t n)` (`t ≥ 1`) to `NEXP` for
  `P/poly` and `NC k`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.7 & Chapter 20]
  [AroraBarak09]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*, Lemma 5.1][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Complexity Turing.MultiTapeTM

/-- **Non-uniform `NC/poly`**: languages over `Bool` decided by polynomial-size,
polylogarithmic-depth fan-in-2 De Morgan circuits (`⋃ i, NC i`). -/
def NCPoly : Set (Language Bool) :=
  ⋃ i, NC i

/-- Membership in `NCPoly`: membership in `NC i` for some `i : ℕ`. -/
theorem mem_NCPoly_iff {L : Language Bool} : L ∈ NCPoly ↔ ∃ i, L ∈ NC i :=
  Set.mem_iUnion

/-- Every level `NC i` is contained in `NCPoly`. -/
theorem NC_subset_NCPoly (i : ℕ) : NC i ⊆ NCPoly :=
  Set.subset_iUnion NC i

/-- **`NC/poly ⊆ P/poly`**: polylogarithmic-depth polynomial-size circuits are polynomial-size. -/
theorem NCPoly_subset_PPoly : NCPoly ⊆ PPoly :=
  Set.iUnion_subset NC_subset_PPoly

/-- **`NC/poly = AC/poly`**: unbounded-fan-in `AND`/`OR` does not change polylogarithmic depth. -/
theorem NCPoly_eq_iUnion_AC : NCPoly = ⋃ i, AC i :=
  iUnion_NC_eq_iUnion_AC

/-- **`NC/poly = TC/poly`**: majority gates do not change polylogarithmic depth. -/
theorem NCPoly_eq_iUnion_TC : NCPoly = ⋃ i, TC i :=
  (Set.iUnion_mono fun i => (NC_subset_AC i).trans (AC_subset_TC i)).antisymm <|
    Set.iUnion_subset fun i => (TC_subset_NC_succ i).trans (Set.subset_iUnion NC (i + 1))

/-- **`NC/poly = THR/poly`**: arbitrary real-weight linear threshold gates do not change
polylogarithmic depth. -/
theorem NCPoly_eq_iUnion_weightedThreshold :
    NCPoly = ⋃ i, PolylogDepth WeightedThreshold.interpretation i :=
  (Set.iUnion_mono fun i => ((NC_subset_AC i).trans (AC_subset_TC i)).trans
    ((PolylogDepth.mono (J := Threshold.interpretation) Threshold.ofMajority).trans
      (PolylogDepth.mono (J := WeightedThreshold.interpretation)
        WeightedThreshold.ofThreshold))).antisymm <|
    Set.iUnion_subset fun i =>
      (WeightedThreshold.polylogDepth_subset_NC_succ i).trans (Set.subset_iUnion NC (i + 1))

/-! ### Prefix hardwiring over the De Morgan basis -/

/-- Hardwire the first `p.length` inputs of a De Morgan circuit `U` to `p` via
`substituteCircuit (prependInputs ...)` (`2` shared constant gates, depth `+ 1`). -/
private def hardwireDeMorgan {n : ℕ} (p : List Bool) (U : Circuit signature (p.length + n) 1) :
    Circuit signature n 1 :=
  U.comp (substituteCircuit (prependInputs (n := n) fun i : Fin p.length => p[i]))

private theorem eval_hardwireDeMorgan {n : ℕ} (p : List Bool)
    (U : Circuit signature (p.length + n) 1) (x : BitString n) :
    (hardwireDeMorgan p U).eval interpretation x =
      U.eval interpretation (BitString.ofList (p.length + n) (p ++ List.ofFn x)) := by
  rw [hardwireDeMorgan, Circuit.eval_comp, eval_substituteCircuit, substitute_prependInputs,
    BitString.ofList_append rfl List.length_ofFn, BitString.ofList_ofFn]
  congr 1
  exact congrArg (Fin.append · x) <| funext fun i => by simp [BitString.ofList]

private theorem hardwireDeMorgan_computes_eval {n : ℕ} (C : Circuit signature n 1)
    (U : Circuit signature ((evalPrefix C).length + n) 1)
    (hUc : U.Computes interpretation
      (single (circuitEvalLanguage.slice ((evalPrefix C).length + n)))) :
    (hardwireDeMorgan (evalPrefix C) U).Computes interpretation (C.eval interpretation) := by
  intro x
  funext o
  rw [Subsingleton.elim o 0, eval_hardwireDeMorgan,
    congrFun (hUc (BitString.ofList _ (evalPrefix C ++ List.ofFn x))) 0]
  simp [single, Language.slice, BitString.ofFn_ofList, mem_circuitEvalLanguage_evalPrefix]

/-! ### Fixed-level collapse of `P/poly` and `NC/poly` -/

/-- If `circuitEvalLanguage ∈ NC k₀`, then every language in `P/poly` belongs to `NC k₀`, so both
`P/poly` and `NC/poly` collapse to the single level `NC k₀` (valid for every `k₀ : ℕ`, including
`k₀ = 0`). -/
theorem PPoly_eq_NC_of_circuitEvalLanguage_mem_NC {k₀ : ℕ}
    (hEval : circuitEvalLanguage ∈ NC k₀) :
    PPoly = NC k₀ ∧ NCPoly = NC k₀ := by
  obtain ⟨cU, sU, hsU, hU⟩ := PolylogDepth.mem_iff.1 hEval
  obtain ⟨cE, dE, hsE⟩ := polynomiallyBounded_iff_le.1 hsU
  have hsub : PPoly ⊆ NC k₀ := by
    intro L hL
    obtain ⟨Cfam, p, hp, hCfam⟩ := mem_PPoly_iff_exists_circuits.1 hL
    let Nbound : ℕ → ℕ := fun n => n + 124 * (p n + 1) * (n + p n + 2)
    have hNpoly : PolynomiallyBounded Nbound := by
      dsimp only [Nbound]
      fun_prop
    obtain ⟨e, he⟩ := PolynomiallyBounded.exists_clog_le_mul_log (s := fun n => Nbound n + 1)
      (by fun_prop)
    refine PolylogDepth.mem_iff.2
      ⟨cU * (e + 1) ^ k₀ + 1, fun n => cE * (Nbound n + 1) ^ dE + 2, by fun_prop, fun n => ?_⟩
    obtain ⟨hCs, hCc⟩ := hCfam n
    set N := (evalPrefix (Cfam n)).length + n
    obtain ⟨U, hUc, hUd, hUs⟩ := hU N
    have hNle : N ≤ Nbound n := by
      have := length_evalPrefix_le_of_le le_rfl (Cfam n) hCs
      dsimp only [N, Nbound]
      omega
    refine ⟨hardwireDeMorgan (evalPrefix (Cfam n)) U,
      fun x => (hardwireDeMorgan_computes_eval (Cfam n) U hUc x).trans (hCc x), ?_, ?_⟩
    · have hlogN : Nat.log 2 N + 1 ≤ (e + 1) * (Nat.log 2 n + 1) := by
        have h1 : Nat.log 2 N ≤ Nat.clog 2 (Nbound n + 1) :=
          (Nat.log_mono_right hNle).trans
            ((Nat.log_le_clog 2 _).trans (Nat.clog_mono_right 2 (Nat.le_succ _)))
        have h2 := h1.trans (he n)
        have h3 : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
        nlinarith
      have hpow : (Nat.log 2 N + 1) ^ k₀ ≤ (e + 1) ^ k₀ * (Nat.log 2 n + 1) ^ k₀ := by
        rw [← Nat.mul_pow]
        exact Nat.pow_le_pow_left hlogN k₀
      have hbase : 1 ≤ (Nat.log 2 n + 1) ^ k₀ := Nat.one_le_pow k₀ _ (Nat.succ_pos _)
      calc (hardwireDeMorgan (evalPrefix (Cfam n)) U).depth
          ≤ U.depth + 1 :=
            (Circuit.depth_comp_le U _).trans (Nat.add_le_add_left (depth_substituteCircuit_le _) _)
        _ ≤ cU * (Nat.log 2 N + 1) ^ k₀ + 1 := Nat.add_le_add_right hUd 1
        _ ≤ cU * ((e + 1) ^ k₀ * (Nat.log 2 n + 1) ^ k₀) + (Nat.log 2 n + 1) ^ k₀ :=
            Nat.add_le_add (Nat.mul_le_mul_left cU hpow) hbase
        _ = (cU * (e + 1) ^ k₀ + 1) * (Nat.log 2 n + 1) ^ k₀ := by ring
    · rw [hardwireDeMorgan, Circuit.size_comp, size_substituteCircuit, Nat.add_comm]
      exact Nat.add_le_add_right ((hUs.trans (hsE N)).trans
        (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left (Nat.add_le_add_right hNle 1) dE))) 2
  exact ⟨hsub.antisymm (NC_subset_PPoly k₀),
    (NCPoly_subset_PPoly.trans hsub).antisymm (NC_subset_NCPoly k₀)⟩

/-- If `P ⊆ NC/poly`, then there exists a fixed depth exponent `k₀` such that
`P/poly = NC k₀` and `NC/poly = NC k₀`. -/
theorem exists_PPoly_eq_NC_of_P_subset_NCPoly
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ NCPoly) :
    ∃ k₀ : ℕ, PPoly = NC k₀ ∧ NCPoly = NC k₀ := by
  obtain ⟨k₀, hk₀⟩ := mem_NCPoly_iff.1 (hP circuitEvalLanguage circuitEvalLanguage_mem_P)
  exact ⟨k₀, PPoly_eq_NC_of_circuitEvalLanguage_mem_NC hk₀⟩

/-- **`P ⊆ NC/poly ↔ P/poly = NC/poly`**: deterministic polynomial time lies in non-uniform `NC`
if and only if all of `P/poly` collapses to `NC/poly`. -/
theorem P_subset_NCPoly_iff_PPoly_eq_NCPoly :
    (∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ NCPoly) ↔ PPoly = NCPoly := by
  constructor
  · intro hP
    obtain ⟨k₀, hPP, hNC⟩ := exists_PPoly_eq_NC_of_P_subset_NCPoly hP
    exact hPP.trans hNC.symm
  · intro hEq L hL
    have hPP : L ∈ PPoly := mem_PPolyOn_encBits_iff.mp (P_subset_PPolyOn hL)
    rwa [← hEq]

/-! ### Uniform + fixed-level circuit collapses for `PSPACE`, `EXP`, and `NEXP` -/

/-- If `PSPACE ⊆ NC/poly`, then `P/poly` and `NC/poly` collapse to a single level `NC k₀`
(containing `PSPACE`) and `PSPACE enc = MA enc` for every encoding `enc`. -/
theorem PSPACE_collapse_of_PSPACE_subset_NCPoly
    (h : ∀ L : Language Bool, (L : Set (List Bool)) ∈ PSPACE encBits → L ∈ NCPoly) :
    (∃ k₀ : ℕ, PPoly = NC k₀ ∧ NCPoly = NC k₀ ∧
      ∀ L : Language Bool, (L : Set (List Bool)) ∈ PSPACE encBits → L ∈ NC k₀) ∧
    ∀ {α : Type} (enc : α ↪ List Bool), PSPACE enc = MA enc := by
  obtain ⟨k₀, hPP, hNC⟩ := exists_PPoly_eq_NC_of_P_subset_NCPoly fun L hL =>
    h L (P_subset_PSPACE hL)
  refine ⟨⟨k₀, hPP, hNC, fun L hL => hNC ▸ h L hL⟩, fun enc =>
    EasyWitness.PSPACE_eq_MA_of_PSPACE_subset_PPoly (fun L hL => NCPoly_subset_PPoly (h L hL)) enc⟩

/-- If `EXP ⊆ NC/poly`, then `P/poly` and `NC/poly` collapse to a single level `NC k₀`
(containing `EXP`) and `EXP enc = MA enc` for every encoding `enc`. -/
theorem EXP_collapse_of_EXP_subset_NCPoly
    (h : ∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ NCPoly) :
    (∃ k₀ : ℕ, PPoly = NC k₀ ∧ NCPoly = NC k₀ ∧
      ∀ L : Language Bool, (L : Set (List Bool)) ∈ EXP encBits → L ∈ NC k₀) ∧
    ∀ {α : Type} (enc : α ↪ List Bool), EXP enc = MA enc := by
  obtain ⟨k₀, hPP, hNC⟩ := exists_PPoly_eq_NC_of_P_subset_NCPoly fun L hL =>
    h L (PSPACE_subset_EXP (P_subset_PSPACE hL))
  refine ⟨⟨k₀, hPP, hNC, fun L hL => hNC ▸ h L hL⟩, fun enc =>
    EXP_eq_MA_of_EXP_subset_PPoly (fun L hL => NCPoly_subset_PPoly (h L hL)) enc⟩

/-- If `NEXP ⊆ NC/poly`, then `P/poly` and `NC/poly` collapse to a single level `NC k₀`
(containing `NEXP`) and `NEXP` collapses to `MA`, `EXP`, `Σ₂ᵖ`, `PH`, and `PSPACE` for every
encoding `enc` [ImpagliazzoKabanetsWigderson2002]. -/
theorem NEXP_collapse_of_NEXP_subset_NCPoly
    (h : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ NCPoly) :
    (∃ k₀ : ℕ, PPoly = NC k₀ ∧ NCPoly = NC k₀ ∧
      ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ NC k₀) ∧
    ∀ {α : Type} (enc : α ↪ List Bool),
      NEXP enc = MA enc ∧ NEXP enc = EXP enc ∧ NEXP enc = SigmaP 2 enc ∧
      NEXP enc = PH enc ∧ NEXP enc = PSPACE enc := by
  have hPPoly : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly :=
    fun L hL => NCPoly_subset_PPoly (h L hL)
  obtain ⟨k₀, hPP, hNC⟩ := exists_PPoly_eq_NC_of_P_subset_NCPoly fun L hL =>
    h L (EXP_subset_NEXP (PSPACE_subset_EXP (P_subset_PSPACE hL)))
  refine ⟨⟨k₀, hPP, hNC, fun L hL => hNC ▸ h L hL⟩, fun enc => ?_⟩
  have hNE : NEXP enc = EXP enc := NEXP_eq_EXP_of_NEXP_subset_PPoly hPPoly enc
  have hNM : NEXP enc = MA enc := NEXP_eq_MA_of_NEXP_subset_PPoly hPPoly enc
  have hNS2 : NEXP enc = SigmaP 2 enc :=
    Set.Subset.antisymm (hNM.le.trans MA_subset_SigmaP_two) (SigmaP_subset_NEXP 2)
  have hNPH : NEXP enc = PH enc :=
    Set.Subset.antisymm (hNS2.le.trans (SigmaP_subset_PH 2))
      (PH_subset_PSPACE.trans (PSPACE_subset_EXP.trans EXP_subset_NEXP))
  have hNPS : NEXP enc = PSPACE enc :=
    Set.Subset.antisymm (hNPH.le.trans PH_subset_PSPACE)
      (PSPACE_subset_EXP.trans EXP_subset_NEXP)
  exact ⟨hNM, hNE, hNS2, hNPH, hNPS⟩

/-! ### Polynomial padding transfers for `P/poly` and `NCᵏ` -/

/-- Polynomial padding transfer: `NTIME(2 ^ n^{1/t}) ⊆ P/poly` (`t ≥ 1`) implies `NEXP ⊆ P/poly`. -/
theorem NEXP_subset_PPoly_of_NTIME_two_pow_nthRoot_subset_PPoly {t : ℕ} (ht : 1 ≤ t)
    (h : ∀ L : Language Bool,
      (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) → L ∈ PPoly) :
    ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly := by
  intro L hL
  obtain ⟨k, hLk⟩ := mem_NEXP_iff.1 hL
  let p : ℕ := t * (k + 1)
  let L_pad : Language Bool := polynomialPadded (L : Set (List Bool)) p
  obtain ⟨cP, dP, hCP⟩ := polynomiallyBounded_iff_le.mp
    (mem_PPoly.mp (h L_pad (polynomialPadded_mem_NTIME_two_pow_nthRoot ht hLk)))
  let M (n : ℕ) : ℕ := 2 * n + 1 + (n + 1) ^ p
  refine mem_PPoly.mpr (PolynomiallyBounded.mono_of_le (g := fun n => cP * (M n + 1) ^ dP + 2)
    (by dsimp only [M]; fun_prop) fun n => ?_)
  have hslice : L.slice n =
      fun x => L_pad.slice (M n) (substitute (paddingSubstitution n ((n + 1) ^ p)) x) := by
    funext x
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, Language.slice_eq_true_iff,
      ofFn_substitute_paddingSubstitution]
    exact (delimit_append_replicate_mem_polynomialPadded_iff (by simp)).symm
  rw [hslice]
  exact (complexity_substitute_le (paddingSubstitution n ((n + 1) ^ p)) (L_pad.slice (M n))).trans
    (Nat.add_le_add_right (hCP (M n)) 2)

/-- Polynomial padding transfer: `NTIME(2 ^ n^{1/t}) ⊆ NC k` (`t ≥ 1`) implies `NEXP ⊆ NC k`. -/
theorem NEXP_subset_NC_of_NTIME_two_pow_nthRoot_subset_NC {k t : ℕ} (ht : 1 ≤ t)
    (h : ∀ L : Language Bool,
      (L : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) → L ∈ NC k) :
    ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ NC k := by
  intro L hL
  obtain ⟨e, hLe⟩ := mem_NEXP_iff.1 hL
  let p : ℕ := t * (e + 1)
  let L_pad : Language Bool := polynomialPadded (L : Set (List Bool)) p
  obtain ⟨c, s, hs, hC⟩ :=
    PolylogDepth.mem_iff.1 (h L_pad (polynomialPadded_mem_NTIME_two_pow_nthRoot ht hLe))
  let M (n : ℕ) : ℕ := 2 * n + 1 + (n + 1) ^ p
  have hM_pb : PolynomiallyBounded M := by dsimp only [M]; fun_prop
  obtain ⟨eM, heM⟩ := PolynomiallyBounded.exists_clog_le_mul_log (s := fun n => M n + 1)
    (by fun_prop)
  refine PolylogDepth.mem_iff.2 ⟨c * (eM + 1) ^ k + 1, fun n => s (M n) + 2, by fun_prop,
    fun n => ?_⟩
  obtain ⟨C, hCc, hCd, hCs⟩ := hC (M n)
  let ρ := paddingSubstitution n ((n + 1) ^ p)
  refine ⟨C.comp (substituteCircuit ρ), fun x => ?_, ?_, ?_⟩
  · funext o
    rw [Subsingleton.elim o 0, Circuit.eval_comp, eval_substituteCircuit,
      Circuit.computes_single_iff.mp hCc, Bool.eq_iff_iff]
    simp only [single_apply, Language.slice_eq_true_iff, ρ, ofFn_substitute_paddingSubstitution]
    exact delimit_append_replicate_mem_polynomialPadded_iff (by simp)
  · have hlogM : Nat.log 2 (M n) + 1 ≤ (eM + 1) * (Nat.log 2 n + 1) := by
      have h1 : Nat.log 2 (M n) ≤ Nat.clog 2 (M n + 1) :=
        (Nat.log_mono_right (Nat.le_succ _)).trans (Nat.log_le_clog 2 _)
      have h2 := h1.trans (heM n)
      have h3 : 1 ≤ Nat.log 2 n + 1 := Nat.succ_pos _
      nlinarith
    have hpow : (Nat.log 2 (M n) + 1) ^ k ≤ (eM + 1) ^ k * (Nat.log 2 n + 1) ^ k := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left hlogM k
    have hbase : 1 ≤ (Nat.log 2 n + 1) ^ k := Nat.one_le_pow k _ (Nat.succ_pos _)
    have hdepth : (C.comp (substituteCircuit ρ)).depth ≤ C.depth + 1 := by
      have := depth_substituteCircuit_le ρ
      circuit_bound
    calc (C.comp (substituteCircuit ρ)).depth
        ≤ C.depth + 1 := hdepth
      _ ≤ c * (Nat.log 2 (M n) + 1) ^ k + 1 := Nat.add_le_add_right hCd 1
      _ ≤ c * ((eM + 1) ^ k * (Nat.log 2 n + 1) ^ k) + (Nat.log 2 n + 1) ^ k :=
          Nat.add_le_add (Nat.mul_le_mul_left c hpow) hbase
      _ = (c * (eM + 1) ^ k + 1) * (Nat.log 2 n + 1) ^ k := by ring
  · simp only [Circuit.size_comp, size_substituteCircuit]
    omega

end Cslib.Circuits.Boolean
