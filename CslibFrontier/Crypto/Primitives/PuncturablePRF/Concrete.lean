/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Primitives.PRG.Circuit
public import CslibFrontier.Crypto.Primitives.PuncturablePRF
import CslibFrontier.Computability.Circuit.Boolean.Equality
import CslibFrontier.Computability.Circuit.Synthesis
import CslibFrontier.Crypto.Primitives.PRG.Game
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Concrete circuit-bounded security and leaf-relation separation for GGM PPRF

Lifts `Cslib.Crypto.ggmPPRF_selective_privacy_of_circuit_secure` into the
`Cslib.Crypto.Game.IndistinguishableWithin` framework for De Morgan circuit tests
(`Cslib.Crypto.PRG.IsCircuitTest`), and exhibits a depth-independent leaf-pair distinguisher
breaking any PRG whose left and right halves satisfy a sparse relation, together with the
`6 * κ + 1`-gate leaf-equality circuit `pprfLeafEqTest`.

## Scope

In keeping with `#5285` and `#11120`, `PRG.IsCircuitTest` charges De Morgan Boolean circuit gate
count directly as a non-uniform complexity resource rather than uniform Turing-machine running
time or adversary description length. The lower bound `advantage_pprfLeafTest_ge` and the
`pprfLeafEqTest` circuit-size bound likewise operate directly in the concrete `PRG.Adversary` /
Boolean-circuit resource model.

## Main definitions

* `Cslib.Crypto.pprfLeafTest` (characterized by `Cslib.Crypto.pprfLeafTest_apply`),
  `Cslib.Crypto.pprfLeafEqTest`: Boolean tests evaluating a relation (respectively equality) on the
  leaf sibling and the punctured value of a packed PPRF output.

## Main results

* `Cslib.Crypto.indistinguishableWithin_pprfSelective_of_prgCircuit`: concrete `IsCircuitTest`
  security of `ggmPuncture` selective privacy with explicit circuit-size overhead and
  `2 * n k * ε` loss.
* `Cslib.Crypto.advantage_pprfLeafTest_ge`, `Cslib.Crypto.complexity_pprfLeafEqTest_le`: general
  sparse leaf-relation `1 - c / 2 ^ κ` advantage lower bound, and the `6 * κ + 1`-gate
  leaf-equality circuit bound at every positive depth.
-/

public section

namespace Cslib.Crypto

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability
open scoped NNReal ENNReal

/-! ### Circuit-bounded selective privacy -/

private theorem secure_of_prgIndistinguishableWithin {κ : ℕ → ℕ}
    {G : ∀ k, PRG.Generator (BitString (κ k)) (BitString (2 * κ k))} {ε : ℕ → ℕ → ℝ≥0}
    (hG : Game.IndistinguishableWithin
      (fun (D : ∀ j, PRG.Adversary (BitString (2 * κ j))) j => (G j).realExperiment (D j))
      (fun (D : ∀ j, PRG.Adversary (BitString (2 * κ j))) j =>
        PRG.Generator.idealExperiment (D j))
      (fun j s (D : ∀ i, PRG.Adversary (BitString (2 * κ i))) => PRG.IsCircuitTest s (D j)) ε)
    (k s : ℕ) :
    (G k).Secure (PRG.IsCircuitTest s) (ε k s) := by
  classical
  intro A hA
  let D : ∀ j, PRG.Adversary (BitString (2 * κ j)) := fun j =>
    if h : j = k then h ▸ A else fun _ => PMF.pure false
  have hDkEq : D k = A := by simp [D]
  have hDk : PRG.IsCircuitTest s (D k) := hDkEq.symm ▸ hA
  have hadv := hG k s D hDk
  dsimp only at hadv
  rw [hDkEq] at hadv
  rw [PRG.Generator.advantage_eq_game]
  exact_mod_cast hadv

/-- **Concrete `IsCircuitTest` security of GGM PPRF selective privacy**: a family of circuit
security bounds `ε` for the length-doubling generators `G` transfers to the selective privacy games
of `ggmPuncture` at `xStar k`, with circuit-size overhead
`(n k + 1) * κ k * (n k * |G k| + 1)` and loss `2 * n k`. -/
theorem indistinguishableWithin_pprfSelective_of_prgCircuit {κ n : ℕ → ℕ}
    (G : ∀ k, PRG.Generator (BitString (κ k)) (BitString (2 * κ k)))
    (xStar : ∀ k, BitString (n k)) {ε : ℕ → ℕ → ℝ≥0}
    (hG : Game.IndistinguishableWithin
      (fun (D : ∀ j, PRG.Adversary (BitString (2 * κ j))) j => (G j).realExperiment (D j))
      (fun (D : ∀ j, PRG.Adversary (BitString (2 * κ j))) j =>
        PRG.Generator.idealExperiment (D j))
      (fun j s (D : ∀ i, PRG.Adversary (BitString (2 * κ i))) => PRG.IsCircuitTest s (D j)) ε) :
    Game.IndistinguishableWithin
      (fun (D : ∀ j, PRG.Adversary (BitString ((n j + 1) * κ j))) k =>
        (pprfRealDist (G k) (xStar k)).bind fun p => D k (packPPRF p.fst.copath p.snd))
      (fun (D : ∀ j, PRG.Adversary (BitString ((n j + 1) * κ j))) k =>
        (pprfIdealDist (G k) (xStar k)).bind fun p => D k (packPPRF p.fst.copath p.snd))
      (fun k t (D : ∀ j, PRG.Adversary (BitString ((n j + 1) * κ j))) =>
        PRG.IsCircuitTest t (D k))
      (fun k t => 2 * (n k : ℝ≥0) *
        ε k (t + (n k + 1) * κ k * (n k * complexity interpretation ⇑(G k) + 1))) := by
  intro k t adversary hD
  rcases hD with ⟨test, htest, hEq⟩
  dsimp only
  rw [hEq]
  exact ggmPPRF_selective_privacy_of_circuit_secure (G k)
    (secure_of_prgIndistinguishableWithin hG k _) (xStar k) test htest

/-! ### Depth-uniform leaf-pair distinguisher -/

/-- Extract `(leafSibling, puncturedEval)` from the packed PPRF output at positive tree depth
`n` (`0 < n`). -/
private def pprfLeafBlockPair {κ n : ℕ} (hn : 0 < n) (z : BitString ((n + 1) * κ)) :
    BitString κ × BitString κ :=
  (BitString.blocksEquiv z ⟨n - 1, by omega⟩,
   BitString.blocksEquiv z ⟨n, Nat.lt_succ_self n⟩)

/-- Boolean distinguisher evaluating a relation `R` on the leaf sibling and punctured value of a
depth-`n` packed PPRF output (`0 < n`). -/
def pprfLeafTest {κ n : ℕ} (hn : 0 < n) (R : BitString κ → BitString κ → Bool) :
    BooleanFunction ((n + 1) * κ) :=
  fun z => R (pprfLeafBlockPair hn z).1 (pprfLeafBlockPair hn z).2

/-- Evaluation equation for `pprfLeafTest` on an arbitrary depth-`n` packed PPRF word. -/
theorem pprfLeafTest_apply {κ n : ℕ} (hn : 0 < n) (R : BitString κ → BitString κ → Bool)
    (z : BitString ((n + 1) * κ)) :
    pprfLeafTest hn R z =
      R (BitString.blocksEquiv z ⟨n - 1, by omega⟩)
        (BitString.blocksEquiv z ⟨n, Nat.lt_succ_self n⟩) := by
  rfl

private theorem pprfLeafBlockPair_packPPRF {κ n : ℕ} (hn : 0 < n) (cp : Fin n → BitString κ)
    (y : BitString κ) :
    pprfLeafBlockPair hn (packPPRF cp y) = (cp ⟨n - 1, by omega⟩, y) := by
  have h1 : BitString.blocksEquiv (packPPRF cp y) ⟨n - 1, by omega⟩ = cp ⟨n - 1, by omega⟩ := by
    simp [packPPRF, Fin.snoc, show n - 1 < n by omega]
  have h2 : BitString.blocksEquiv (packPPRF cp y) ⟨n, Nat.lt_succ_self n⟩ = y := by
    simp [packPPRF, Fin.snoc]
  exact Prod.ext h1 h2

private theorem evalBits_last {κ : ℕ} (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (m : ℕ) (k : BitString κ) (x : BitString (m + 1)) :
    GGM.evalBits G k x =
      BitString.block (G (GGM.evalBits G k (Fin.init x)))
        (finTwoEquiv.symm (x ⟨m, Nat.lt_succ_self m⟩)) := by
  induction m generalizing k with
  | zero =>
    change GGM.evalBits G (BitString.block (G k) (finTwoEquiv.symm (x 0))) (Fin.tail x) = _
    have hinit : Fin.init x = Fin.elim0 := Subsingleton.elim _ _
    rw [hinit]
    rfl
  | succ m ih =>
    change GGM.evalBits G (BitString.block (G k) (finTwoEquiv.symm (x 0))) (Fin.tail x) = _
    rw [ih _ (Fin.tail x)]
    rfl

private theorem ggmPuncture_copath_last {κ : ℕ}
    (G : PRG.Generator (BitString κ) (BitString (2 * κ)))
    (m : ℕ) (k : BitString κ) (x : BitString (m + 1)) :
    (ggmPuncture G k x).copath ⟨m, Nat.lt_succ_self m⟩ =
      BitString.block (G (GGM.evalBits G k (Fin.init x)))
        (finTwoEquiv.symm !(x ⟨m, Nat.lt_succ_self m⟩)) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    change (ggmPuncture G (BitString.block (G k) (finTwoEquiv.symm (x 0)))
      (Fin.tail x)).copath ⟨m, Nat.lt_succ_self m⟩ = _
    rw [ih]
    rfl

private theorem realGame_pprfLeafTest {κ n : ℕ} (hn : 0 < n)
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n)
    (R : BitString κ → BitString κ → Bool)
    (hR : ∀ s : BitString κ,
      R (BitString.block (G s) 0) (BitString.block (G s) 1) = true ∧
      R (BitString.block (G s) 1) (BitString.block (G s) 0) = true) :
    ((pprfRealDist G xStar).bind fun p =>
      PMF.pure (pprfLeafTest hn R (packPPRF p.fst.copath p.snd))) = PMF.pure true := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  subst hm
  have hval (k : BitString κ) :
      pprfLeafTest hn R (packPPRF (ggmPuncture G k xStar).copath (GGM.evalBits G k xStar)) =
        true := by
    rw [pprfLeafTest, pprfLeafBlockPair_packPPRF]
    have hc := ggmPuncture_copath_last G m k xStar
    have he := evalBits_last G m k xStar
    simp only [Nat.succ_sub_one] at hc he ⊢
    rw [hc, he]
    cases hx : xStar ⟨m, Nat.lt_succ_self m⟩
    · exact (hR _).2
    · exact (hR _).1
  simp only [pprfRealDist, PMF.bind_map, Function.comp_def, hval]
  exact PMF.bind_const _ _

private theorem idealGame_pprfLeafTest_le {κ n c : ℕ} (hn : 0 < n)
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n)
    (R : BitString κ → BitString κ → Bool)
    (hcard : ∀ sib : BitString κ, (Finset.univ.filter fun y => R sib y = true).card ≤ c) :
    ((pprfIdealDist G xStar).bind fun p =>
      PMF.pure (pprfLeafTest hn R (packPPRF p.fst.copath p.snd))) true ≤
      (c : ℝ≥0∞) / 2 ^ κ := by
  rw [pprfIdealDist, PMF.bind_bind]
  refine PMF.bind_apply_le_on_support _ fun k _ => ?_
  simp only [PMF.bind_map, Function.comp_def, pprfLeafTest, pprfLeafBlockPair_packPPRF]
  have h := PMF.bind_pure_decide_apply_true (PMF.uniformOfFintype (BitString κ))
    fun y => R ((ggmPuncture G k xStar).copath ⟨n - 1, by omega⟩) y = true
  simp only [Bool.decide_eq_true] at h
  rw [h]
  refine (PMF.toOuterMeasure_uniformOfFintype_le_div (A := c) (B := 2 ^ κ) (by positivity)
    ?_).trans_eq (by simp)
  rw [BitString.card, mul_comm]
  exact Nat.mul_le_mul_right _ (hcard _)

/-- **General sparse leaf-relation attack on GGM PPRF**: for every positive depth `n`, every
`xStar`, and any relation `R` satisfied by `(left, right)` and `(right, left)` of `G s` on all
seeds while matching at most `c` second components per first component, `pprfLeafTest hn R`
distinguishes `pprfRealDist G xStar` from `pprfIdealDist G xStar` with advantage at least
`1 - c / 2 ^ κ`. -/
theorem advantage_pprfLeafTest_ge {κ n c : ℕ} (hn : 0 < n)
    (G : PRG.Generator (BitString κ) (BitString (2 * κ))) (xStar : BitString n)
    (R : BitString κ → BitString κ → Bool)
    (hR : ∀ s : BitString κ,
      R (BitString.block (G s) 0) (BitString.block (G s) 1) = true ∧
      R (BitString.block (G s) 1) (BitString.block (G s) 0) = true)
    (hcard : ∀ sib : BitString κ, (Finset.univ.filter fun y => R sib y = true).card ≤ c) :
    1 - (c : ℝ≥0) / 2 ^ κ ≤
      Game.advantage
        ((pprfRealDist G xStar).bind fun p =>
          PMF.pure (pprfLeafTest hn R (packPPRF p.fst.copath p.snd)))
        ((pprfIdealDist G xStar).bind fun p =>
          PMF.pure (pprfLeafTest hn R (packPPRF p.fst.copath p.snd))) := by
  rw [realGame_pprfLeafTest hn G xStar R hR, Game.advantage_pure_true_left,
    Game.failProbability_eq]
  refine tsub_le_tsub_left ?_ 1
  ennreal_to_nnreal [Game.succProbability] using idealGame_pprfLeafTest_le hn G xStar R hcard

/-- Leaf-equality distinguisher checking `leafSibling == puncturedEval` in `packPPRF`. -/
@[expose] def pprfLeafEqTest {κ n : ℕ} (hn : 0 < n) : BooleanFunction ((n + 1) * κ) :=
  pprfLeafTest hn fun a b => decide (a = b)

/-- `pprfLeafEqTest hn` has De Morgan circuit complexity at most `6 * κ + 1`, independent of the
positive PPRF depth `n`: it is the equality formula `Formula.equalBits` on the two selected
blocks. -/
theorem complexity_pprfLeafEqTest_le {κ n : ℕ} (hn : 0 < n) :
    complexity interpretation (single (pprfLeafEqTest (κ := κ) hn)) ≤ 6 * κ + 1 := by
  have hfn : pprfLeafEqTest (κ := κ) hn =
      (Formula.equalBits (n := (n + 1) * κ)
        (fun j : Fin κ => finProdFinEquiv ((⟨n - 1, by omega⟩ : Fin (n + 1)), j))
        (fun j : Fin κ => finProdFinEquiv ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)), j))).eval
        interpretation := by
    funext z
    refine Bool.eq_iff_iff.mpr ?_
    rw [Formula.eval_equalBits_iff]
    simp only [pprfLeafEqTest, pprfLeafTest, pprfLeafBlockPair]
    exact decide_eq_true_iff.trans Iff.rfl
  rw [hfn]
  simpa using Synthesis.complexity_le (Formula.synthesis_eval interpretation
    (Formula.equalBits (n := (n + 1) * κ)
      (fun j : Fin κ => finProdFinEquiv ((⟨n - 1, by omega⟩ : Fin (n + 1)), j))
      (fun j : Fin κ => finProdFinEquiv ((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)), j))))

end Cslib.Crypto
