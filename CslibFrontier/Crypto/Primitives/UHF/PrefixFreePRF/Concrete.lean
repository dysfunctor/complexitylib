/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.HashThenPRF
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Concrete sharpness attacks for prefix-free PRFs and universal-hash PRFs

Collision and two-query distinguishing attacks for:
1. Extending a prefix-free PRF into a single-pair or multi-query computational UHF
   (`CslibFrontier/Crypto/Primitives/UHF/PrefixFreePRF.lean`, [BonehShoup2023], Theorems 7.3–7.4).
2. Composing a universal hash function with a fixed-input PRF
   (`CslibFrontier/Crypto/Computational/PseudorandomFunction/HashThenPRF.lean`, [BonehShoup2023],
   §7.3, Theorem 7.7).

For certified uniform PPT security reductions, see those parent modules.

## Main definitions

* `Cslib.Crypto.UHF.constCollisionPair`: deterministic single-pair collision guess.
* `Cslib.Crypto.PRF.twoQueryEqualityDistinguisher`: `2`-query equality distinguisher.

## Main results

* `Cslib.Crypto.UHF.succProbability_collisionGame_constCollisionPair_eq_one`: exact `= 1`
  single-pair collision attack against arbitrary key-independent colliding pairs.
* `Cslib.Crypto.PRF.isQueryBounded_twoQueryEqualityDistinguisher`,
  `Cslib.Crypto.PRF.advantage_hashThenPRFWord_twoQueryEquality_eq`,
  `Cslib.Crypto.PRF.advantage_prfOn_twoQueryEquality_eq`: `2`-query budget and exact
  `1 - (2 ^ outLen n)⁻¹` distinguishing advantage against arbitrary colliding pairs.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Definitions 4.2, 4.4, 4.5, 7.2–7.4, Theorems 7.3 (pp. 258–259), 7.4 (pp. 259–260), and
  Theorem 7.7 (§7.3, pp. 262–265).
-/

public section

namespace Cslib.Crypto

open Probability
open scoped ENNReal NNReal

namespace UHF

/-! ### Exact `= 1` collision attack on colliding pairs -/

/-- Deterministic collision guess submitting `(m₀, m₁)` independently of setup `d`. -/
@[expose] def constCollisionPair {D M : Type} (m₀ m₁ : M) :
    ℕ × D → ProbComp (CollisionGuess M) :=
  fun _ => pure ⟨m₀, m₁⟩

/-- **Exact `= 1` collision attack on any colliding pair `(m₀, m₁)`** in `UHF.collisionGame`:
for any setup-indexed hash `H` where distinct valid `(m₀, m₁)` collide for every key in the
support of `setup n`, `constCollisionPair m₀ m₁` succeeds with probability `1`. -/
theorem succProbability_collisionGame_constCollisionPair_eq_one
    {D M : Type} {K Y : D → Type} [∀ d, Fintype (K d)] [∀ d, Nonempty (K d)]
    [DecidableEq M] [∀ d, DecidableEq (Y d)]
    (setup : ℕ → ProbComp D) (valid : ℕ → D → M → Bool)
    (H : ℕ → (d : D) → K d → M → Y d) {m₀ m₁ : M} (hne : m₀ ≠ m₁) (n : ℕ)
    (hv₀ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d m₀ = true)
    (hv₁ : ∀ d ∈ (ProbComp.eval (setup n)).support, valid n d m₁ = true)
    (hcoll : ∀ d ∈ (ProbComp.eval (setup n)).support, ∀ k : K d, H n d k m₀ = H n d k m₁) :
    Game.succProbability (collisionGame setup valid H (constCollisionPair m₀ m₁) n) = 1 := by
  simp only [collisionGame, Game.withSetup, constCollisionPair, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_uniform, PMF.pure_bind]
  refine Game.succProbability_bind_eq_of_support _ fun d hd =>
    Game.succProbability_bind_eq_of_support _ fun k _ =>
      Game.succProbability_eq_one_iff.mpr (by simp [hne, hv₀ d hd, hv₁ d hd, hcoll d hd k])

end UHF

namespace PRF

/-! ### Two-query colliding-pair PRF attacks -/

/-- `2`-query distinguisher querying distinct `m₀, m₁` and checking whether the two oracle replies
are equal (`y₀ == y₁`). -/
@[expose] def twoQueryEqualityDistinguisher (m₀ m₁ : List Bool) : OracleDistinguisher :=
  fun _ _ => do
    let y₀ ← ProbOracleComp.query ((), m₀)
    let y₁ ← ProbOracleComp.query ((), m₁)
    return decide (y₀ = y₁)

/-- `twoQueryEqualityDistinguisher` makes at most `2` queries. -/
theorem isQueryBounded_twoQueryEqualityDistinguisher (m₀ m₁ : List Bool) (n : ℕ) :
    (twoQueryEqualityDistinguisher m₀ m₁ n []).IsQueryBounded 2 :=
  ((ProbOracleComp.IsQueryBounded.query ((), m₀)).bind fun _ =>
    (ProbOracleComp.IsQueryBounded.query ((), m₁)).bind fun _ =>
      OracleComp.IsCostBounded.pure _ 0).mono (by omega)

private theorem uniformList_pair_eq_apply_true (k : ℕ) :
    ((BitString.uniformList k).bind fun a =>
      (BitString.uniformList k).map fun b => decide (a = b)) true =
      ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  rw [BitString.uniformList]
  have h1 :
      ((PMF.uniformOfFintype (BitString k)).map List.ofFn).bind (fun a =>
        ((PMF.uniformOfFintype (BitString k)).map List.ofFn).map fun b => decide (a = b)) =
      (PMF.uniformOfFintype (BitString k)).bind fun a =>
        (PMF.uniformOfFintype (BitString k)).bind fun b => PMF.pure (decide (a = b)) := by
    rw [PMF.bind_map]
    refine congrArg ((PMF.uniformOfFintype (BitString k)).bind ·) (funext fun a => ?_)
    dsimp only [Function.comp_def]
    rw [PMF.map_comp]
    simp only [Function.comp_def, List.ofFn_injective.eq_iff]
    rfl
  rw [h1]
  refine Probability.PMF.bind_apply_of_forall _ fun a => ?_
  rw [Probability.PMF.uniformOfFintype_bind_decide_eq_apply_true a]
  simp [BitString]

private theorem advantage_pureTrue_prfIdealGameOn_twoQuery_eq
    (real : Game) (outLen : ℕ → ℕ) (valid : ℕ → List Bool → Bool)
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (n : ℕ) (hreal : real = PMF.pure true)
    (hv₀ : valid n m₀ = true) (hv₁ : valid n m₁ = true) :
    Game.advantage real
      (ProbComp.eval (prfIdealGameOn valid outLen
        (twoQueryEqualityDistinguisher m₀ m₁) n)) =
      1 - ((2 : ℝ≥0) ^ outLen n)⁻¹ := by
  have hfresh : ∀ (w : List Bool) (cache : List (List Bool × List Bool)),
      valid n w = true → cache.lookup w = none →
      ProbComp.eval (cachedRandomFunctionOracle (valid n) (outLen n) w cache) =
        (BitString.uniformList (outLen n)).map fun v => (v, (w, v) :: cache) :=
    fun w cache hw hl => by
      simp [cachedRandomFunctionOracle, cachedSamplerOracle, hw,
        memoize_of_none _ w cache hl, BitString.eval_sampleList]
  have hstep₀ := hfresh m₀ [] hv₀ rfl
  have hstep₁ : ∀ reply,
      ProbComp.eval (cachedRandomFunctionOracle (valid n) (outLen n) m₁ [(m₀, reply)]) =
        (BitString.uniformList (outLen n)).map fun v => (v, (m₁, v) :: [(m₀, reply)]) :=
    fun reply => hfresh m₁ [(m₀, reply)] hv₁
      (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne.symm])
  have hideal : ProbComp.eval (prfIdealGameOn valid outLen
      (twoQueryEqualityDistinguisher m₀ m₁) n) =
      (BitString.uniformList (outLen n)).bind fun a =>
        (BitString.uniformList (outLen n)).map fun b => decide (a = b) := by
    simp only [prfIdealGameOn, twoQueryEqualityDistinguisher, ProbComp.eval_map,
      ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, hstep₀, hstep₁, PMF.bind_map,
      PMF.map_bind, PMF.pure_map, Function.comp_def]
    rfl
  rw [hreal, hideal, Game.advantage_pure_true_left, Game.failProbability_eq, Game.succProbability,
    uniformList_pair_eq_apply_true]
  simp [ENNReal.toNNReal_ofNat]

/-- **Two-query hash-then-PRF break on arbitrary colliding pairs**: if `H n key m₀ = H n key m₁`
for every `keyLen n`-bit hash key, then `hashThenPRFWordRealGame` answers both `m₀` and `m₁`
identically (probability `1`), while `hashThenPRFWordIdealRun` answers independently, giving exact
advantage `1 - (2 ^ outLen n)⁻¹`. -/
theorem advantage_hashThenPRFWord_twoQueryEquality_eq (keyLen outLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (H : ℕ → List Bool → List Bool → List Bool)
    (F : List Bool → List Bool → List Bool) {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (n : ℕ)
    (hcoll : ∀ key, key.length = keyLen n → H n key m₀ = H n key m₁)
    (hv₀ : valid n m₀ = true) (hv₁ : valid n m₁ = true) :
    Game.advantage
      (ProbComp.eval (hashThenPRFWordRealGame keyLen valid H F
        (twoQueryEqualityDistinguisher m₀ m₁) n))
      ((ProbComp.eval (hashThenPRFWordIdealRun outLen valid
        (twoQueryEqualityDistinguisher m₀ m₁) (n, []))).map Prod.fst) =
      1 - ((2 : ℝ≥0) ^ outLen n)⁻¹ := by
  have hreal : ProbComp.eval (hashThenPRFWordRealGame keyLen valid H F
      (twoQueryEqualityDistinguisher m₀ m₁) n) = PMF.pure true := by
    simp only [hashThenPRFWordRealGame, hashThenPRF, twoQueryEqualityDistinguisher,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, hv₀, hv₁, ↓reduceIte, PMF.pure_bind]
    refine (PMF.bind_congr_on_support (BitString.uniformList (keyLen n)) _
      (fun _ => PMF.pure true) fun key hkey => ?_).trans (PMF.bind_const _ _)
    have hklen : key.length = keyLen n := BitString.length_of_mem_support_uniformList hkey
    simp only [hcoll key hklen, decide_true, PMF.bind_const]
  rw [PRF.eval_hashThenPRFWordIdealRun_map_fst_eq_prfIdealGameOn]
  exact advantage_pureTrue_prfIdealGameOn_twoQuery_eq _ outLen valid hne n hreal hv₀ hv₁

/-- **Two-query domain-restricted PRF break on arbitrary colliding pairs** in `prfRealGameOn` vs
`prfIdealGameOn`: if `family key m₀ = family key m₁` for every `n`-bit key (for example when
`family` truncates inputs to a shared prefix), then querying distinct valid `(m₀, m₁)` achieves
exact advantage `1 - (2 ^ outLen n)⁻¹`. -/
theorem advantage_prfOn_twoQueryEquality_eq (outLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Bool) (family : List Bool → List Bool → List Bool)
    {m₀ m₁ : List Bool} (hne : m₀ ≠ m₁) (n : ℕ)
    (hcoll : ∀ key, key.length = n → family key m₀ = family key m₁)
    (hv₀ : valid n m₀ = true) (hv₁ : valid n m₁ = true) :
    Game.advantage
      (ProbComp.eval (prfRealGameOn valid family (twoQueryEqualityDistinguisher m₀ m₁) n))
      (ProbComp.eval (prfIdealGameOn valid outLen (twoQueryEqualityDistinguisher m₀ m₁) n)) =
      1 - ((2 : ℝ≥0) ^ outLen n)⁻¹ := by
  have hreal : ProbComp.eval
      (prfRealGameOn valid family (twoQueryEqualityDistinguisher m₀ m₁) n) = PMF.pure true := by
    simp only [prfRealGameOn, prfOracleOn, twoQueryEqualityDistinguisher,
      ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, ProbOracleComp.run_bind,
      ProbOracleComp.run_query, ProbOracleComp.run_pure, hv₀, hv₁, ↓reduceIte, PMF.pure_bind]
    refine (PMF.bind_congr_on_support (BitString.uniformList n) _ (fun _ => PMF.pure true)
      fun key hkey => ?_).trans (PMF.bind_const _ _)
    have hklen : key.length = n := BitString.length_of_mem_support_uniformList hkey
    simp only [hcoll key hklen, decide_true]
  exact advantage_pureTrue_prfIdealGameOn_twoQuery_eq _ outLen valid hne n hreal hv₀ hv₁

end PRF

end Cslib.Crypto
