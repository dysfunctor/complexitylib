/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Game.Retry
public import CslibFrontier.Crypto.Protocols.MPC.CDS
public import CslibFrontier.Crypto.Protocols.MPC.PSM
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Crypto.Protocols.PerfectSecrecy.Concrete
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Probability.StatisticalDistance.Zero
import CslibFrontier.Tactic.ENNRealToNNReal

/-!
# Statistical Security, Randomness-Perturbation Stability, and Lower Bounds for `MPC.PSM`

This module develops concrete-security, statistical-relaxation, and lower-bound theory for
Private Simultaneous Messages (`PSMScheme` in `CslibFrontier/Crypto/Protocols/MPC/PSM.lean`,
`#11047`):

1. **Statistical `(δ, ε)` PSM, `withRandDist` perturbation, and games (`Game.SuccWithin`,
   `Game.IndistinguishableWithin`):**
   * `PSMScheme.IsApproxCorrect` and `PSMScheme.IsStatisticallyPrivate`: `CloseTo` statistical
     correctness (`δ`) and simulation privacy (`ε`), coinciding with `IsCorrect` and
     `IsPerfectlyPrivate` at `0` and satisfying the `ε`-to-`2 * ε` pairwise closeness sandwich.
   * `PSMScheme.withRandDist`: replacing shared randomness by a `ρ`-close law `Q` preserves
     statistical correctness within `δ + ρ` (`isApproxCorrect_withRandDist`) and privacy within
     `ε + ρ` (`isStatisticallyPrivate_withRandDist`), lifting to concrete `Game.SuccWithin` and
     `2 * ε n + 2 * ρ n` `Game.IndistinguishableWithin` bounds (`psmCorrectError_succWithin`,
     `psmMsg_indistinguishableWithin_withRandDist`), a `CloseTo` variational characterization
     (`psmMsg_indistinguishableWithin_iff_closeTo`), and a uniform fiber-guessing bound
     `(K : ℝ≥0)⁻¹ + ε` (`psmFiberGuess_succWithin`).
   * `cdsOfPSM_isApproxCorrect`, `cdsOfPSM_msgDist_closeTo`,
     `cdsOfPSMBool_isApproxCorrect`, `cdsOfPSMBool_msgDist_closeTo`: extend the GIKM
     `PSMScheme → CDSScheme` reductions (`CDS.lean`, [GertnerIshaiKushilevitzMalkin2000]) from
     `(δ, ε)` statistical PSM to `δ`-approximate CDS correctness and `2 * ε` pairwise
     `msgDist` closeness.
2. **2-party PSM fooling-set randomness, communication, and concentration lower bounds
   (`IsFoolingSet`):**
   * `foolingSet_sum_msgDist_le_one`: for any `IsCorrect` 2-party PSM `P` and any
     `Cslib.Communication.IsFoolingSet` `S`, `∑ q ∈ S, P.msgDist ((piFinTwoEquiv X).symm q) m ≤ 1`.
   * `foolingSet_enc_injOn`, `foolingSet_card_enc_le`, `foolingSet_card_msg_le`: correctness alone
     forces per-party injectivity (`S.card ≤ Fintype.card (M i)` for each `i : Fin 2`) and
     `S.card ^ 2 ≤ Fintype.card (∀ i : Fin 2, M i)`.
   * `foolingSet_card_rand_le`: correctness and perfect privacy force `S.card ≤ Fintype.card R`.
   * Instantiations proving exact `|G|` shared-randomness optimality for `fknAddPSM G`
     (`add_card_rand_ge`), `|G| ^ 2 ≤ |∀ i, M i|` (`add_card_msg_ge`), `|α|` for equality
     (`equality_card_rand_ge`), `2 ^ n` outcomes (`n` bits) for disjointness
     (`disjointness_card_rand_ge`), `2 ≤ |R|` for Boolean `AND` (`and_card_rand_ge`), and
     correctness-only `S.card ≤ |G| ^ (Q.toList.length / 2)` for `kilianMonoidPSM`
     (`kilianMonoidPSM_foolingSet_card_le`).
   * Quantitative randomness-shortage advantage `(S.card - |R|) / (S.card - 1)` when
     `|R| < S.card` (`exists_foolingSet_advantage_ge_of_card_rand_lt`), exact advantage `1` for
     deterministic 2-party PSM (`advantage_psmPoint_subsingleton_eq_one`), and concentrated-coin
     advantage `≥ 2 * w₀ - 1` (`foolingSet_advantage_ge_of_rand_ge`).
3. **Randomness-bias tightness on `fknAddPSM` and `psmOfEncScheme` key shortage:**
   * `advantage_fknAddPSM_mixWith`: mixing point mass `r₀` with weight `ch true` via
     `Cslib.Crypto.mixWith` (within `CloseTo` distance `ch true` of uniform) yields exact
     distinguishing advantage `(ch true).toNNReal` on `fknAddPSM G` (`g ≠ 0`), while omitting one
     outcome (`uniformOfFinset (univ.erase r₀)`, within `CloseTo` distance `|G|⁻¹` via
     `PMF.dist_uniformOfFinset_of_card_le`) yields exact advantage
     `((Fintype.card G - 1 : ℕ) : ℝ≥0)⁻¹` (`advantage_fknAddPSM_erase_uniform`).
   * `exists_psmOfEncScheme_advantage_ge`: lifts the quantitative `|K|⁻¹` key-shortage extension
     of Shannon's key-count argument (`CslibFrontier/Crypto/Protocols/PerfectSecrecy/Concrete.lean`)
     to 1-party `psmOfEncScheme`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.PSMScheme.withRandDist`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.IsApproxCorrect`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.IsStatisticallyPrivate`: statistical relaxation and
  shared-randomness replacement for `PSMScheme`.
* `Cslib.Crypto.Protocols.MPC.psmCorrectErrorGame`,
  `Cslib.Crypto.Protocols.MPC.psmMsgGame`,
  `Cslib.Crypto.Protocols.MPC.psmFiberGuessGame`: concrete decoding-error, message-distinguishing,
  and fiber-guessing games.
* `Cslib.Crypto.Protocols.MPC.psmPointDistinguisher`,
  `Cslib.Crypto.Protocols.MPC.psmImageDistinguisher`: Lean-computable point-equality and
  hardwired finite-support indicator distinguishers (without encoded TM/Word-RAM certificates).

## Main results

* `Cslib.Crypto.Protocols.MPC.PSMScheme.closeTo_msgDist_of_isStatisticallyPrivate`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.isStatisticallyPrivate_of_closeTo_eq`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.isApproxCorrect_withRandDist`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.isStatisticallyPrivate_withRandDist`: statistical
  privacy sandwich and randomness-perturbation stability.
* `Cslib.Crypto.Protocols.MPC.psmCorrectError_succWithin`,
  `Cslib.Crypto.Protocols.MPC.psmCorrectError_succWithin_withRandDist`,
  `Cslib.Crypto.Protocols.MPC.psmMsg_indistinguishableWithin_iff_closeTo`,
  `Cslib.Crypto.Protocols.MPC.psmMsg_indistinguishableWithin_of_isStatisticallyPrivate`,
  `Cslib.Crypto.Protocols.MPC.psmMsg_indistinguishableWithin_withRandDist`,
  `Cslib.Crypto.Protocols.MPC.psmFiberGuess_succWithin`,
  `Cslib.Crypto.Protocols.MPC.cdsOfPSM_isApproxCorrect`,
  `Cslib.Crypto.Protocols.MPC.cdsOfPSM_msgDist_closeTo`,
  `Cslib.Crypto.Protocols.MPC.cdsOfPSMBool_isApproxCorrect`,
  `Cslib.Crypto.Protocols.MPC.cdsOfPSMBool_msgDist_closeTo`: concrete game bounds and GIKM CDS
  transfers.
* `Cslib.Crypto.Protocols.MPC.PSMScheme.foolingSet_enc_injOn`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.foolingSet_msg_injOn`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.foolingSet_card_enc_le`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.foolingSet_card_msg_le`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.foolingSet_sum_msgDist_le_one`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.foolingSet_card_rand_le`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.advantage_psmPoint_subsingleton_eq_one`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.exists_foolingSet_advantage_ge_of_card_rand_lt`,
  `Cslib.Crypto.Protocols.MPC.not_foolingSet_indistinguishableWithin_of_card_rand_lt`,
  `Cslib.Crypto.Protocols.MPC.PSMScheme.foolingSet_advantage_ge_of_rand_ge`,
  `Cslib.Crypto.Protocols.MPC.add_card_rand_ge`,
  `Cslib.Crypto.Protocols.MPC.add_card_msg_ge`,
  `Cslib.Crypto.Protocols.MPC.equality_card_rand_ge`,
  `Cslib.Crypto.Protocols.MPC.disjointness_card_rand_ge`,
  `Cslib.Crypto.Protocols.MPC.and_card_rand_ge`,
  `Cslib.Crypto.Protocols.MPC.kilianMonoidPSM_foolingSet_card_le`: fooling-set lower bounds,
  protocol instantiations, and randomness-shortage breaks.
* `Cslib.Crypto.Protocols.MPC.advantage_fknAddPSM_mixWith`,
  `Cslib.Crypto.Protocols.MPC.not_fknAddPSM_mixWith_indistinguishableWithin_lt`,
  `Cslib.Crypto.Protocols.MPC.advantage_fknAddPSM_erase_uniform`,
  `Cslib.Crypto.Protocols.MPC.exists_psmOfEncScheme_advantage_ge`: bias tightness and key shortage.

## Scope and gaps

* Positive and negative concrete game bounds are information-theoretic and quantify over
  arbitrary `{Resource}` and `Within` without encoded multi-tape TM/Word-RAM runtime or
  description-size certificates (matching
  `CslibFrontier/Crypto/Protocols/PerfectSecrecy/Concrete.lean` and
  `CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/Concrete.lean`). Refutations
  using `psmImageDistinguisher` rely on the caller-supplied admissibility hypothesis `hw` for
  hardwired tuple lists of size up to `Fintype.card R`.
* Internal `[FeigeKilianNaor1994]` and `[GertnerIshaiKushilevitzMalkin2000]` theorem/page
  locators are omitted because the primary PDFs were not inspected locally (`manual/sources.md`).
  The statistical `(δ, ε)` relaxations, `withRandDist` perturbation stability bounds, and 2-party
  fooling-set, randomness-shortage, and bias-tightness bounds in this module are original library
  extensions rather than numbered theorems from `[FeigeKilianNaor1994]` or
  `[GertnerIshaiKushilevitzMalkin2000]`.

## References

* [U. Feige, J. Kilian, M. Naor, *A minimal model for secure computation (extended
  abstract)*][FeigeKilianNaor1994], STOC 1994, pp. 554–563.
* [Y. Gertner, Y. Ishai, E. Kushilevitz, T. Malkin, *Protecting Data Privacy in Private
  Information Retrieval Schemes*][GertnerIshaiKushilevitzMalkin2000], J. Comput. Syst. Sci. 60(3),
  pp. 592–629, 2000.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.BranchingPrograms Cslib.Communication
open Cslib.Crypto Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### 1. Statistical Security, Imperfect-Randomness Perturbation, and Games -/

section StatisticalPSM

variable {ι : Type*} {X M : ι → Type*} {R Y : Type*}

/-- Replace a `PSMScheme`'s shared randomness law `S.randDist` by `P` while keeping `S.enc` and
`S.dec` unchanged. -/
@[expose] def PSMScheme.withRandDist (S : PSMScheme ι X M R Y) (P : PMF R) :
    PSMScheme ι X M R Y where
  randDist := P
  enc := S.enc
  dec := S.dec

/-- Statistical correctness of a PSM scheme for `f` within total-variation distance `δ`: for every
input tuple `x`, `S.outDist x` is within `CloseTo` distance `δ` of `PMF.pure (f x)`. -/
@[expose] def PSMScheme.IsApproxCorrect (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y)
    (δ : ℝ≥0∞) : Prop :=
  ∀ x, CloseTo (S.outDist x) (PMF.pure (f x)) δ

/-- Statistical simulation privacy of a PSM scheme for `f` within distance `ε`: there exists a
simulator `Sim` depending only on `f x` whose output lies within `CloseTo` distance `ε` of
`S.msgDist x` for every `x`. -/
@[expose] def PSMScheme.IsStatisticallyPrivate (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y)
    (ε : ℝ≥0∞) : Prop :=
  ∃ Sim : Y → PMF (∀ i, M i), ∀ x, CloseTo (S.msgDist x) (Sim (f x)) ε

/-- Exact correctness coincides with `0`-approximate correctness. -/
theorem PSMScheme.isCorrect_iff_isApproxCorrect_zero (S : PSMScheme ι X M R Y)
    (f : (∀ i, X i) → Y) :
    S.IsCorrect f ↔ S.IsApproxCorrect f 0 := by
  rw [S.isCorrect_iff_outDist_eq_pure f]
  exact ⟨fun h x => by rw [h x]; exact CloseTo.refl _, fun h x => eq_of_closeTo_zero (h x)⟩

/-- Monotonicity of `IsApproxCorrect` in the error tolerance. -/
theorem PSMScheme.isApproxCorrect_mono {S : PSMScheme ι X M R Y} {f : (∀ i, X i) → Y}
    {δ₁ δ₂ : ℝ≥0∞} (h : S.IsApproxCorrect f δ₁) (hle : δ₁ ≤ δ₂) :
    S.IsApproxCorrect f δ₂ :=
  fun x => (h x).mono hle

/-- Exact perfect privacy coincides with `0`-statistical privacy. -/
theorem PSMScheme.isPerfectlyPrivate_iff_isStatisticallyPrivate_zero
    (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) :
    S.IsPerfectlyPrivate f ↔ S.IsStatisticallyPrivate f 0 := by
  constructor
  · rintro ⟨Sim, hSim⟩
    exact ⟨Sim, fun x => by rw [hSim x]; exact CloseTo.refl _⟩
  · rintro ⟨Sim, hSim⟩
    exact ⟨Sim, fun x => eq_of_closeTo_zero (hSim x)⟩

/-- Monotonicity of `IsStatisticallyPrivate` in the distance tolerance. -/
theorem PSMScheme.isStatisticallyPrivate_mono {S : PSMScheme ι X M R Y} {f : (∀ i, X i) → Y}
    {ε₁ ε₂ : ℝ≥0∞} (h : S.IsStatisticallyPrivate f ε₁) (hle : ε₁ ≤ ε₂) :
    S.IsStatisticallyPrivate f ε₂ := by
  obtain ⟨Sim, hSim⟩ := h
  exact ⟨Sim, fun x => (hSim x).mono hle⟩

/-- `ε`-statistical privacy implies `2 * ε` pairwise `CloseTo` closeness on every pair of inputs
having the same function output. -/
theorem PSMScheme.closeTo_msgDist_of_isStatisticallyPrivate
    {S : PSMScheme ι X M R Y} {f : (∀ i, X i) → Y} {ε : ℝ≥0∞}
    (hpriv : S.IsStatisticallyPrivate f ε) {x x' : ∀ i, X i} (hfx : f x = f x') :
    CloseTo (S.msgDist x) (S.msgDist x') (2 * ε) := by
  obtain ⟨Sim, hSim⟩ := hpriv
  have h1 := hSim x
  have h2 := (hSim x').symm
  rw [← hfx] at h2
  simpa only [two_mul] using h1.trans h2

/-- Conversely, pairwise `ε`-closeness of `msgDist` on equal-output input pairs gives
`ε`-statistical simulation privacy whenever the message space is nonempty. -/
theorem PSMScheme.isStatisticallyPrivate_of_closeTo_eq [Nonempty (∀ i, M i)]
    (S : PSMScheme ι X M R Y) (f : (∀ i, X i) → Y) {ε : ℝ≥0∞}
    (h : ∀ x x', f x = f x' → CloseTo (S.msgDist x) (S.msgDist x') ε) :
    S.IsStatisticallyPrivate f ε := by
  classical
  obtain ⟨m₀⟩ := ‹Nonempty (∀ i, M i)›
  refine ⟨Function.extend f S.msgDist (fun _ => PMF.pure m₀), fun x => ?_⟩
  have hex : ∃ x', f x' = f x := ⟨x, rfl⟩
  rw [Function.extend_def, dite_eq_left hex]
  exact h x hex.choose hex.choose_spec.symm

/-- Replacing `S.randDist` by a `ρ`-close distribution `P` perturbs `msgDist` by at most `ρ`. -/
theorem PSMScheme.closeTo_withRandDist_msgDist (S : PSMScheme ι X M R Y) {P : PMF R}
    {ρ : ℝ≥0∞} (hP : CloseTo P S.randDist ρ) (x : ∀ i, X i) :
    CloseTo ((S.withRandDist P).msgDist x) (S.msgDist x) ρ :=
  hP.map (S.msg x)

/-- Replacing `S.randDist` by a `ρ`-close distribution `P` perturbs `outDist` by at most `ρ`. -/
theorem PSMScheme.closeTo_withRandDist_outDist (S : PSMScheme ι X M R Y) {P : PMF R}
    {ρ : ℝ≥0∞} (hP : CloseTo P S.randDist ρ) (x : ∀ i, X i) :
    CloseTo ((S.withRandDist P).outDist x) (S.outDist x) ρ :=
  (S.closeTo_withRandDist_msgDist hP x).map S.dec

/-- Replacing `S.randDist` by a `ρ`-close law `P` preserves `δ`-approximate correctness within
error `δ + ρ`. -/
theorem PSMScheme.isApproxCorrect_withRandDist {S : PSMScheme ι X M R Y} {f : (∀ i, X i) → Y}
    {δ ρ : ℝ≥0∞} (hcorr : S.IsApproxCorrect f δ) {P : PMF R} (hP : CloseTo P S.randDist ρ) :
    (S.withRandDist P).IsApproxCorrect f (δ + ρ) := fun x => by
  rw [add_comm]
  exact (S.closeTo_withRandDist_outDist hP x).trans (hcorr x)

/-- Replacing `S.randDist` by a `ρ`-close law `P` preserves `ε`-statistical privacy within error
`ε + ρ`. -/
theorem PSMScheme.isStatisticallyPrivate_withRandDist {S : PSMScheme ι X M R Y}
    {f : (∀ i, X i) → Y} {ε ρ : ℝ≥0∞} (hpriv : S.IsStatisticallyPrivate f ε) {P : PMF R}
    (hP : CloseTo P S.randDist ρ) :
    (S.withRandDist P).IsStatisticallyPrivate f (ε + ρ) := by
  obtain ⟨Sim, hSim⟩ := hpriv
  refine ⟨Sim, fun x => ?_⟩
  rw [add_comm]
  exact (S.closeTo_withRandDist_msgDist hP x).trans (hSim x)

end StatisticalPSM

section ConcreteGames

/-- Concrete decoding-error game for a family of PSM schemes `S` computing `f`: an adversary
samples an input tuple `x` via `A n`, runs `(S n).outDist x`, and wins (`true`) when the decoded
output differs from `f n x`. -/
@[expose] noncomputable def psmCorrectErrorGame {ι : ℕ → Type} {X M : ∀ n, ι n → Type}
    {R Y : ℕ → Type} (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (f : ∀ n, (∀ i, X n i) → Y n) [∀ n, DecidableEq (Y n)]
    (A : ∀ n, ProbComp (∀ i, X n i)) (n : ℕ) : Game :=
  (ProbComp.eval (A n)).bind fun x => ((S n).outDist x).map fun y => decide (y ≠ f n x)

/-- Statistical `δ n`-approximate correctness gives concrete `Game.SuccWithin` error bound `δ n`
over arbitrary `{Resource}` and `Within`. -/
theorem psmCorrectError_succWithin {Resource : Type*} {ι : ℕ → Type} {X M : ∀ n, ι n → Type}
    {R Y : ℕ → Type} (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (f : ∀ n, (∀ i, X n i) → Y n) [∀ n, DecidableEq (Y n)] {δ : ℕ → ℝ≥0}
    (hcorr : ∀ n, (S n).IsApproxCorrect (f n) (δ n))
    (Within : ℕ → Resource → (∀ n, ProbComp (∀ i, X n i)) → Prop) :
    Game.SuccWithin (psmCorrectErrorGame S f) Within (fun n _ => δ n) := by
  intro n _ A _
  refine Game.succProbability_bind_le_of_support _ _ fun x _ => ?_
  rw [Game.succProbability_map_le_iff_toOuterMeasure_le]
  have hpure := closeTo_pure_iff.mp (hcorr n x)
  simpa [Set.compl_def, ne_eq] using hpure

/-- Perturbed randomness `P n` within `CloseTo` distance `ρ n` of `(S n).randDist` bounds
decoding failure in `Game.SuccWithin` by `δ n + ρ n`. -/
theorem psmCorrectError_succWithin_withRandDist {Resource : Type*} {ι : ℕ → Type}
    {X M : ∀ n, ι n → Type} {R Y : ℕ → Type}
    (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (f : ∀ n, (∀ i, X n i) → Y n) [∀ n, DecidableEq (Y n)]
    (P : ∀ n, PMF (R n)) {δ ρ : ℕ → ℝ≥0}
    (hcorr : ∀ n, (S n).IsApproxCorrect (f n) (δ n))
    (hP : ∀ n, CloseTo (P n) (S n).randDist (ρ n))
    (Within : ℕ → Resource → (∀ n, ProbComp (∀ i, X n i)) → Prop) :
    Game.SuccWithin (psmCorrectErrorGame (fun n => (S n).withRandDist (P n)) f)
      Within (fun n _ => δ n + ρ n) :=
  psmCorrectError_succWithin _ f
    (fun n => by
      simpa only [ENNReal.coe_add] using (S n).isApproxCorrect_withRandDist (hcorr n) (hP n))
    Within

/-- Concrete referee message-distinguishing experiment for a family of PSM schemes `S` on
challenge inputs `(x₀, x₁)` and challenge bit `b`. -/
@[expose] noncomputable def psmMsgGame {ι : ℕ → Type} {X M : ∀ n, ι n → Type}
    {R Y : ℕ → Type} (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (x₀ x₁ : ∀ n, ∀ i, X n i) (b : Bool)
    (D : ∀ n, (∀ i, M n i) → Game) (n : ℕ) : Game :=
  ((S n).msgDist (if b then x₁ n else x₀ n)).bind (D n)

/-- Variational equivalence: unrestricted `Game.IndistinguishableWithin` for `psmMsgGame` is
equivalent to pointwise `CloseTo` closeness of `(S n).msgDist (x₀ n)` and
`(S n).msgDist (x₁ n)`. -/
theorem psmMsg_indistinguishableWithin_iff_closeTo {Resource : Type*} [Nonempty Resource]
    {ι : ℕ → Type} {X M : ∀ n, ι n → Type} {R Y : ℕ → Type}
    (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (x₀ x₁ : ∀ n, ∀ i, X n i) (ε : ℕ → ℝ≥0) :
    Game.IndistinguishableWithin
        (psmMsgGame S x₀ x₁ false) (psmMsgGame S x₀ x₁ true)
        (fun (_ : ℕ) (_ : Resource) (_ : ∀ n, (∀ i, M n i) → Game) => True) (fun n _ => ε n) ↔
      ∀ n, CloseTo ((S n).msgDist (x₀ n)) ((S n).msgDist (x₁ n)) (ε n) := by
  classical
  constructor
  · intro hind n
    rw [Game.closeTo_iff_forall_advantage_bind_le]
    intro test
    let r₀ : Resource := Classical.arbitrary Resource
    let D : ∀ k, (∀ i, M k i) → Game :=
      fun k m => if h : k = n then test (h ▸ m) else PMF.pure false
    have hadv := hind n r₀ D trivial
    have hDn : D n = test := by
      funext m
      simp [D]
    simpa only [psmMsgGame, Bool.false_eq_true, ↓reduceIte, hDn] using hadv
  · intro hclose n _ D _
    simpa only [psmMsgGame, Bool.false_eq_true, ↓reduceIte] using
      Game.advantage_bind_le_of_closeTo (hclose n) (D n)

/-- `ε n`-statistical privacy yields concrete `2 * ε n` `Game.IndistinguishableWithin` message
indistinguishability across equal-output inputs `(x₀, x₁)` over arbitrary `{Resource}` and
`Within`. -/
theorem psmMsg_indistinguishableWithin_of_isStatisticallyPrivate {Resource : Type*}
    {ι : ℕ → Type} {X M : ∀ n, ι n → Type} {R Y : ℕ → Type}
    (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (f : ∀ n, (∀ i, X n i) → Y n) {ε : ℕ → ℝ≥0}
    (hpriv : ∀ n, (S n).IsStatisticallyPrivate (f n) (ε n))
    {x₀ x₁ : ∀ n, ∀ i, X n i} (hfx : ∀ n, f n (x₀ n) = f n (x₁ n))
    (Within : ℕ → Resource → (∀ n, (∀ i, M n i) → Game) → Prop) :
    Game.IndistinguishableWithin
      (psmMsgGame S x₀ x₁ false) (psmMsgGame S x₀ x₁ true) Within (fun n _ => 2 * ε n) :=
  fun n _ D _ => by
    simpa only [psmMsgGame, Bool.false_eq_true, ↓reduceIte] using
      Game.advantage_bind_le_of_closeTo
        (by simpa [ENNReal.coe_mul] using
          (S n).closeTo_msgDist_of_isStatisticallyPrivate (hpriv n) (hfx n))
        (D n)

/-- Imperfect-randomness stability in `Game.IndistinguishableWithin`: replacing `(S n).randDist`
by a `ρ n`-close law `P n` preserves message privacy on equal-output pairs within
`2 * ε n + 2 * ρ n` (hence `2 * ρ n` when `S n` is perfectly private). -/
theorem psmMsg_indistinguishableWithin_withRandDist {Resource : Type*}
    {ι : ℕ → Type} {X M : ∀ n, ι n → Type} {R Y : ℕ → Type}
    (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (f : ∀ n, (∀ i, X n i) → Y n) (P : ∀ n, PMF (R n)) {ε ρ : ℕ → ℝ≥0}
    (hpriv : ∀ n, (S n).IsStatisticallyPrivate (f n) (ε n))
    (hP : ∀ n, CloseTo (P n) (S n).randDist (ρ n))
    {x₀ x₁ : ∀ n, ∀ i, X n i} (hfx : ∀ n, f n (x₀ n) = f n (x₁ n))
    (Within : ℕ → Resource → (∀ n, (∀ i, M n i) → Game) → Prop) :
    Game.IndistinguishableWithin
      (psmMsgGame (fun n => (S n).withRandDist (P n)) x₀ x₁ false)
      (psmMsgGame (fun n => (S n).withRandDist (P n)) x₀ x₁ true)
      Within (fun n _ => 2 * ε n + 2 * ρ n) := by
  have hpriv' : ∀ n, ((S n).withRandDist (P n)).IsStatisticallyPrivate (f n) (ε n + ρ n : ℝ≥0) :=
    fun n => by
      simpa only [ENNReal.coe_add] using
        (S n).isStatisticallyPrivate_withRandDist (hpriv n) (hP n)
  simpa only [mul_add] using
    psmMsg_indistinguishableWithin_of_isStatisticallyPrivate
      (fun n => (S n).withRandDist (P n)) f hpriv' hfx Within

/-- Concrete uniform fiber-index prediction game: draw `k ← uniformOfFintype (Fin K)`, sample a
referee message tuple `m ← (S n).msgDist (p n k)`, and pass `m` to guesser `A n`. -/
@[expose] noncomputable def psmFiberGuessGame {K : ℕ} [NeZero K] {ι : ℕ → Type}
    {X M : ∀ n, ι n → Type} {R Y : ℕ → Type}
    (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (p : ∀ n, Fin K → ∀ i, X n i)
    (A : ∀ n, (∀ i, M n i) → PMF (Fin K)) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin K)).bind fun k =>
    ((S n).msgDist (p n k)).bind fun m => (A n m).map fun k' => decide (k' = k)

/-- Under `ε n`-statistical privacy on a constant-output tuple family `p n : Fin K → ...`, any
unbounded guesser predicts the hidden input index with probability at most `(K : ℝ≥0)⁻¹ + ε n`. -/
theorem psmFiberGuess_succWithin {K : ℕ} [NeZero K] {Resource : Type*}
    {ι : ℕ → Type} {X M : ∀ n, ι n → Type} {R Y : ℕ → Type}
    (S : ∀ n, PSMScheme (ι n) (X n) (M n) (R n) (Y n))
    (f : ∀ n, (∀ i, X n i) → Y n) (p : ∀ n, Fin K → ∀ i, X n i) (c : ∀ n, Y n)
    (hc : ∀ n k, f n (p n k) = c n) {ε : ℕ → ℝ≥0}
    (hpriv : ∀ n, (S n).IsStatisticallyPrivate (f n) (ε n))
    (Within : ℕ → Resource → (∀ n, (∀ i, M n i) → PMF (Fin K)) → Prop) :
    Game.SuccWithin (psmFiberGuessGame S p) Within (fun n _ => (K : ℝ≥0)⁻¹ + ε n) := by
  intro n _ A _
  obtain ⟨Sim, hSim⟩ := hpriv n
  simpa only [psmFiberGuessGame, Fintype.card_fin] using
    Game.succProbability_uniform_bind_le_of_closeTo
      (fun k => (S n).msgDist (p n k)) (Sim (c n))
      (fun k => by simpa [hc n k] using hSim (p n k)) (A n)

end ConcreteGames

/-! ### 2. Statistical GIKM PSM → CDS Reductions (`cdsOfPSM`, `cdsOfPSMBool`) -/

section StatisticalCDS

/-- Conditional-release statistical correctness of `cdsOfPSM` under `δ`-approximate PSM
correctness. -/
theorem cdsOfPSM_isApproxCorrect {ι : Type*} {X M : ι → Type*} {S R : Type*}
    (psm : PSMScheme ι (fun i => X i × S) M R (Option S))
    (P : (∀ i, X i) → Bool) (i₀ : ι) (s₀ : S) {δ : ℝ≥0∞}
    (hcorr : psm.IsApproxCorrect
      (fun xs => if P (fun i => (xs i).1) then some (xs i₀).2 else none) δ)
    (x : ∀ i, X i) (hPx : P x = true) (s : S) :
    CloseTo (((cdsOfPSM psm s₀).msgDist x s).map ((cdsOfPSM psm s₀).dec x)) (PMF.pure s) δ := by
  have hmap : CloseTo ((psm.outDist fun i => (x i, s)).map fun o => o.getD s₀)
      ((PMF.pure (if P x then some s else none)).map fun o => o.getD s₀) δ :=
    (hcorr fun i => (x i, s)).map fun o => o.getD s₀
  have hlhs : ((cdsOfPSM psm s₀).msgDist x s).map ((cdsOfPSM psm s₀).dec x) =
      (psm.outDist fun i => (x i, s)).map fun o => o.getD s₀ := by
    simp only [cdsOfPSM, CDSScheme.msgDist, PSMScheme.outDist, PSMScheme.msgDist, PMF.map_comp]
    rfl
  have hrhs : (PMF.pure (if P x then some s else none)).map (fun o => o.getD s₀) =
      PMF.pure s := by
    simp [hPx]
  rw [hlhs, ← hrhs]
  exact hmap

/-- Statistical secret-hiding privacy of `cdsOfPSM` within `2 * ε` when `¬ P x = true`. -/
theorem cdsOfPSM_msgDist_closeTo {ι : Type*} {X M : ι → Type*} {S R : Type*}
    (psm : PSMScheme ι (fun i => X i × S) M R (Option S))
    (P : (∀ i, X i) → Bool) (i₀ : ι) (s₀ : S) {ε : ℝ≥0∞}
    (hpriv : psm.IsStatisticallyPrivate
      (fun xs => if P (fun i => (xs i).1) then some (xs i₀).2 else none) ε)
    (x : ∀ i, X i) (hPx : ¬ P x = true) (s s' : S) :
    CloseTo ((cdsOfPSM psm s₀).msgDist x s) ((cdsOfPSM psm s₀).msgDist x s') (2 * ε) := by
  have hfalse : P x = false := Bool.eq_false_iff.mpr hPx
  exact psm.closeTo_msgDist_of_isStatisticallyPrivate hpriv (by simp [hfalse])

/-- Conditional-release statistical correctness of `cdsOfPSMBool` under `δ`-approximate 1-bit PSM
correctness. -/
theorem cdsOfPSMBool_isApproxCorrect {ι : Type*} {X M : ι → Type*} {R : Type*}
    (psm : PSMScheme ι (fun i => X i × Bool) M R Bool)
    (P : (∀ i, X i) → Bool) (i₀ : ι) {δ : ℝ≥0∞}
    (hcorr : psm.IsApproxCorrect (fun xs => P (fun i => (xs i).1) && (xs i₀).2) δ)
    (x : ∀ i, X i) (hPx : P x = true) (s : Bool) :
    CloseTo (((cdsOfPSMBool psm).msgDist x s).map ((cdsOfPSMBool psm).dec x)) (PMF.pure s) δ := by
  have hmap := hcorr fun i => (x i, s)
  have hlhs : ((cdsOfPSMBool psm).msgDist x s).map ((cdsOfPSMBool psm).dec x) =
      psm.outDist fun i => (x i, s) := rfl
  have hrhs : PMF.pure (P (fun i => ((fun i => (x i, s)) i).1) && (x i₀, s).2) =
      PMF.pure s := by
    simp [hPx]
  rw [hlhs, ← hrhs]
  exact hmap

/-- Statistical secret-hiding privacy of `cdsOfPSMBool` within `2 * ε` when `¬ P x = true`. -/
theorem cdsOfPSMBool_msgDist_closeTo {ι : Type*} {X M : ι → Type*} {R : Type*}
    (psm : PSMScheme ι (fun i => X i × Bool) M R Bool)
    (P : (∀ i, X i) → Bool) (i₀ : ι) {ε : ℝ≥0∞}
    (hpriv : psm.IsStatisticallyPrivate (fun xs => P (fun i => (xs i).1) && (xs i₀).2) ε)
    (x : ∀ i, X i) (hPx : ¬ P x = true) (s s' : Bool) :
    CloseTo ((cdsOfPSMBool psm).msgDist x s) ((cdsOfPSMBool psm).msgDist x s') (2 * ε) := by
  have hfalse : P x = false := Bool.eq_false_iff.mpr hPx
  exact psm.closeTo_msgDist_of_isStatisticallyPrivate hpriv (by simp [hfalse])

end StatisticalCDS

/-! ### 3. Fooling-Set Randomness, Communication, and Concentration Lower Bounds -/

section FoolingLowerBounds

/-- For any party `i : Fin 2` and any supported randomness outcome `r`, party `i`'s encoder
`q ↦ P.enc i ((piFinTwoEquiv X).symm q i) r` of an `IsCorrect` 2-party PSM is injective on every
fooling set `S`. -/
theorem PSMScheme.foolingSet_enc_injOn {X M : Fin 2 → Type*} {R Y : Type*}
    (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y} (hcorr : P.IsCorrect f)
    {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S)
    {r : R} (hr : r ∈ P.randDist.support) (i : Fin 2) :
    Set.InjOn (fun q : X 0 × X 1 => P.enc i ((piFinTwoEquiv X).symm q i) r) S := by
  intro q hq q' hq' heq
  have hc (x : ∀ j : Fin 2, X j) : P.dec (P.msg x r) = f x :=
    (P.isCorrect_iff_forall_support f).mp hcorr x r hr
  have hdec {u v : X 0 × X 1} (hv : v ∈ S)
      (hm : P.msg ((piFinTwoEquiv X).symm u) r = P.msg ((piFinTwoEquiv X).symm v) r) :
      f ((piFinTwoEquiv X).symm u) = c :=
    (hc _).symm.trans ((congrArg P.dec hm).trans ((hc _).trans (hF.1 v hv)))
  fin_cases i
  · exact hF.2 q hq q' hq'
      (hdec hq' (funext fun ⟨j, hj⟩ => match j, hj with | 0, _ => heq | 1, _ => rfl))
      (hdec hq (funext fun ⟨j, hj⟩ => match j, hj with | 0, _ => heq.symm | 1, _ => rfl))
  · exact hF.2 q hq q' hq'
      (hdec hq (funext fun ⟨j, hj⟩ => match j, hj with | 0, _ => rfl | 1, _ => heq.symm))
      (hdec hq' (funext fun ⟨j, hj⟩ => match j, hj with | 0, _ => rfl | 1, _ => heq))

/-- For any supported randomness outcome `r`, the message map
`q ↦ P.msg ((piFinTwoEquiv X).symm q) r` of an `IsCorrect` 2-party PSM is injective on every
fooling set `S`. -/
theorem PSMScheme.foolingSet_msg_injOn {X M : Fin 2 → Type*} {R Y : Type*}
    (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y} (hcorr : P.IsCorrect f)
    {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S)
    {r : R} (hr : r ∈ P.randDist.support) :
    Set.InjOn (fun q : X 0 × X 1 => P.msg ((piFinTwoEquiv X).symm q) r) S :=
  fun _ hq _ hq' heq => P.foolingSet_enc_injOn hcorr hF hr 0 hq hq' (congrFun heq 0)

/-- **Per-Party Message-Space Lower Bound (Correctness Only)**: for each party `i : Fin 2`, any
`IsCorrect` 2-party PSM for a function admitting a fooling set `S` requires at least `S.card`
distinct party-`i` messages (`S.card ≤ Fintype.card (M i)`). -/
theorem PSMScheme.foolingSet_card_enc_le {X M : Fin 2 → Type*} {R Y : Type*}
    (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y} (hcorr : P.IsCorrect f)
    {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S)
    (i : Fin 2) [Fintype (M i)] :
    S.card ≤ Fintype.card (M i) := by
  classical
  obtain ⟨r, hr⟩ := P.randDist.support_nonempty
  simpa using Finset.card_le_card_of_injOn
    (fun q : X 0 × X 1 => P.enc i ((piFinTwoEquiv X).symm q i) r)
    (fun _ _ => Finset.mem_univ _) (P.foolingSet_enc_injOn hcorr hF hr i)

/-- **Total Message-Space Lower Bound (Correctness Only)**: any `IsCorrect` 2-party PSM for a
function admitting a fooling set `S` requires `S.card ^ 2 ≤ Fintype.card (∀ i : Fin 2, M i)`
(product of the two per-party bounds `foolingSet_card_enc_le`). -/
theorem PSMScheme.foolingSet_card_msg_le {X M : Fin 2 → Type*} {R Y : Type*}
    [∀ i : Fin 2, Fintype (M i)] (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y}
    (hcorr : P.IsCorrect f) {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S) :
    S.card ^ 2 ≤ Fintype.card (∀ i : Fin 2, M i) := by
  rw [Fintype.card_pi, Fin.prod_univ_two, sq]
  exact Nat.mul_le_mul (P.foolingSet_card_enc_le hcorr hF 0) (P.foolingSet_card_enc_le hcorr hF 1)

/-- **Fundamental Fooling-Set Disjointness Inequality**: across any fooling set `S` of an
`IsCorrect` 2-party PSM `P`, every message tuple `m` satisfies
`∑ q ∈ S, P.msgDist ((piFinTwoEquiv X).symm q) m ≤ 1`. -/
theorem PSMScheme.foolingSet_sum_msgDist_le_one {X M : Fin 2 → Type*} {R Y : Type*}
    (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y} (hcorr : P.IsCorrect f)
    {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S)
    (m : ∀ i : Fin 2, M i) :
    ∑ q ∈ S, P.msgDist ((piFinTwoEquiv X).symm q) m ≤ 1 := by
  classical
  simp_rw [PSMScheme.msgDist, PMF.map_apply]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine (tsum_le_tsum fun r => ?_).trans_eq P.randDist.tsum_coe
  by_cases hr : r ∈ P.randDist.support
  · by_cases hex : ∃ q ∈ S, m = P.msg ((piFinTwoEquiv X).symm q) r
    · obtain ⟨q₀, hq₀, hm⟩ := hex
      rw [Finset.sum_eq_single q₀]
      · simp [hm]
      · intro q hq hne
        simp only [ite_eq_right_iff]
        intro hm'
        exact absurd (P.foolingSet_msg_injOn hcorr hF hr hq₀ hq (hm.symm.trans hm')) hne.symm
      · intro hq₀'
        exact absurd hq₀ hq₀'
    · push Not at hex
      rw [Finset.sum_eq_zero fun q hq => by rw [ite_eq_right (hex q hq)]]
      exact zero_le
  · have hr0 : P.randDist r = 0 := (PMF.apply_eq_zero_iff _ _).mpr hr
    simp [hr0]

/-- Lean-computable point-equality referee distinguisher `m ↦ pure (decide (m = mStar))` (without
encoded multi-tape TM/Word-RAM runtime or description-size certificates). -/
@[expose] def psmPointDistinguisher {M : Type*} [DecidableEq M] (mStar : M) (m : M) :
    ProbComp Bool :=
  pure (decide (m = mStar))

/-- Lean-computable finite-support indicator distinguisher `m ↦ pure (decide (m ∈ img))` (hardwiring
explicitly given tuples `img`, without TM/Word-RAM runtime or description-size certificates). -/
@[expose] def psmImageDistinguisher {M : Type*} [DecidableEq M] (img : Finset M) (m : M) :
    ProbComp Bool :=
  pure (decide (m ∈ img))

private theorem succProbability_psmImageDistinguisher_self {X M : Fin 2 → Type*} {R Y : Type*}
    [Fintype R] [DecidableEq (∀ i : Fin 2, M i)] (P : PSMScheme (Fin 2) X M R Y)
    (q₀ : X 0 × X 1) :
    Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q₀)).bind
      (fun m => ProbComp.eval (psmImageDistinguisher
        (Finset.univ.image (P.msg ((piFinTwoEquiv X).symm q₀))) m))) = 1 :=
  Game.succProbability_bind_eq_of_support _ fun m hm => by
    rw [PSMScheme.msgDist, PMF.mem_support_map_iff] at hm
    obtain ⟨r, -, rfl⟩ := hm
    simp [psmImageDistinguisher, Finset.mem_image, Game.succProbability_eq_one_iff]

private theorem sum_succ_img_le_card_rand {X M : Fin 2 → Type*} {R Y : Type*}
    [Fintype R] [DecidableEq (∀ i : Fin 2, M i)]
    (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y} (hcorr : P.IsCorrect f)
    {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S) (q₀ : X 0 × X 1) :
    let img := Finset.univ.image (P.msg ((piFinTwoEquiv X).symm q₀))
    let D : (∀ i : Fin 2, M i) → Game := fun m => ProbComp.eval (psmImageDistinguisher img m)
    ∑ q ∈ S, Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D) ≤
      (Fintype.card R : ℝ≥0) := by
  classical
  intro img D
  have hhit (q : X 0 × X 1) :
      ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D) true =
        ∑ m ∈ img, P.msgDist ((piFinTwoEquiv X).symm q) m := by
    simp only [D, psmImageDistinguisher, ProbComp.eval_pure, PMF.bind_apply]
    rw [tsum_eq_sum (s := img)]
    · exact Finset.sum_congr rfl fun m hm => by simp [hm]
    · intro m hm
      simp [hm]
  have henn : ∑ q ∈ S, ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D) true ≤
      (Fintype.card R : ℝ≥0∞) := by
    simp_rw [hhit]
    rw [Finset.sum_comm]
    calc ∑ m ∈ img, ∑ q ∈ S, P.msgDist ((piFinTwoEquiv X).symm q) m
        ≤ ∑ _m ∈ img, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun m _ => P.foolingSet_sum_msgDist_le_one hcorr hF m
      _ = (img.card : ℝ≥0∞) := by simp
      _ ≤ (Fintype.card R : ℝ≥0∞) :=
          Nat.cast_le.mpr (Finset.card_image_le.trans_eq Finset.card_univ)
  ennreal_to_nnreal [Game.succProbability] at henn
  exact henn

/-- **Fooling-Set Randomness Lower Bound**: any `IsCorrect` and `IsPerfectlyPrivate` 2-party PSM
over a finite randomness space `R` computing a function with a fooling set `S` requires
`S.card ≤ Fintype.card R`. -/
theorem PSMScheme.foolingSet_card_rand_le {X M : Fin 2 → Type*} {R Y : Type*} [Fintype R]
    (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y}
    (hcorr : P.IsCorrect f) (hpriv : P.IsPerfectlyPrivate f)
    {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S) :
    S.card ≤ Fintype.card R := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
  · simp
  have hsum := sum_succ_img_le_card_rand P hcorr hF q₀
  dsimp only at hsum
  have hterm : ∀ q ∈ S,
      Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind
        (fun m => ProbComp.eval (psmImageDistinguisher
          (Finset.univ.image (P.msg ((piFinTwoEquiv X).symm q₀))) m))) = 1 := by
    intro q hq
    rw [P.msgDist_eq_of_isPerfectlyPrivate hpriv ((hF.1 q hq).trans (hF.1 q₀ hq₀).symm)]
    exact succProbability_psmImageDistinguisher_self P q₀
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  exact Nat.cast_le.mp hsum

/-- **Deterministic 2-Party PSM Break**: if `R` is subsingleton (zero shared randomness) and `P`
is `IsCorrect` for a function with a 2-point fooling set `q₀ ≠ q₁`, then `psmPointDistinguisher`
attains exact distinguishing advantage `1`. -/
theorem PSMScheme.advantage_psmPoint_subsingleton_eq_one {X M : Fin 2 → Type*} {R Y : Type*}
    [Subsingleton R] [DecidableEq (∀ i : Fin 2, M i)]
    (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y} (hcorr : P.IsCorrect f)
    {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S)
    {q₀ q₁ : X 0 × X 1} (hq₀ : q₀ ∈ S) (hq₁ : q₁ ∈ S) (hne : q₀ ≠ q₁) (r₀ : R) :
    Game.advantage
      ((P.msgDist ((piFinTwoEquiv X).symm q₀)).bind
        (fun m => ProbComp.eval (psmPointDistinguisher (P.msg ((piFinTwoEquiv X).symm q₀) r₀) m)))
      ((P.msgDist ((piFinTwoEquiv X).symm q₁)).bind
        (fun m => ProbComp.eval (psmPointDistinguisher (P.msg ((piFinTwoEquiv X).symm q₀) r₀) m))) =
      1 := by
  have hr₀ : P.randDist = PMF.pure r₀ := eq_of_subsingleton P.randDist (PMF.pure r₀)
  have hmsg : P.msg ((piFinTwoEquiv X).symm q₀) r₀ ≠ P.msg ((piFinTwoEquiv X).symm q₁) r₀ :=
    fun heq => hne (P.foolingSet_msg_injOn hcorr hF (by simp [hr₀]) hq₀ hq₁ heq)
  have h0 : (P.msgDist ((piFinTwoEquiv X).symm q₀)).bind
      (fun m => ProbComp.eval (psmPointDistinguisher (P.msg ((piFinTwoEquiv X).symm q₀) r₀) m)) =
      PMF.pure true := by
    simp [PSMScheme.msgDist, hr₀, psmPointDistinguisher]
  have h1 : (P.msgDist ((piFinTwoEquiv X).symm q₁)).bind
      (fun m => ProbComp.eval (psmPointDistinguisher (P.msg ((piFinTwoEquiv X).symm q₀) r₀) m)) =
      PMF.pure false := by
    simp only [PSMScheme.msgDist, hr₀, psmPointDistinguisher, ProbComp.eval_pure, PMF.pure_map,
      PMF.pure_bind]
    rw [decide_eq_false hmsg.symm]
  rw [h0, h1]
  exact Game.advantage_pure_of_ne (by decide)

/-- **Quantitative Randomness-Shortage Advantage Bound**: when `Fintype.card R < S.card` on a
fooling set `S` (`q₀ ∈ S`) of an `IsCorrect` 2-party PSM `P`, `psmImageDistinguisher` on the
`R`-image (size at most `Fintype.card R`) of `q₀` separates `q₀` from some `q₁ ∈ S` (`q₁ ≠ q₀`)
with advantage at least `(S.card - Fintype.card R : ℝ≥0) / (S.card - 1 : ℝ≥0)`. -/
theorem PSMScheme.exists_foolingSet_advantage_ge_of_card_rand_lt
    {X M : Fin 2 → Type*} {R Y : Type*} [Fintype R] [DecidableEq (∀ i : Fin 2, M i)]
    (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y} (hcorr : P.IsCorrect f)
    {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S)
    {q₀ : X 0 × X 1} (hq₀ : q₀ ∈ S) (hR : Fintype.card R < S.card) :
    ∃ q₁ ∈ S, q₁ ≠ q₀ ∧
      ((S.card - Fintype.card R : ℝ≥0) / (S.card - 1 : ℝ≥0)) ≤
        Game.advantage
          ((P.msgDist ((piFinTwoEquiv X).symm q₀)).bind
            (fun m => ProbComp.eval
              (psmImageDistinguisher (Finset.univ.image (P.msg ((piFinTwoEquiv X).symm q₀))) m)))
          ((P.msgDist ((piFinTwoEquiv X).symm q₁)).bind
            (fun m => ProbComp.eval
              (psmImageDistinguisher (Finset.univ.image (P.msg ((piFinTwoEquiv X).symm q₀)))
                m))) := by
  classical
  let img : Finset (∀ i : Fin 2, M i) := Finset.univ.image (P.msg ((piFinTwoEquiv X).symm q₀))
  let D : (∀ i : Fin 2, M i) → Game := fun m => ProbComp.eval (psmImageDistinguisher img m)
  obtain ⟨r₀, _⟩ := P.randDist.support_nonempty
  have h1R : 1 ≤ Fintype.card R := Fintype.card_pos_iff.mpr ⟨r₀⟩
  have h1S : 1 < S.card := lt_of_le_of_lt h1R hR
  have h0_succ : Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q₀)).bind D) = 1 :=
    succProbability_psmImageDistinguisher_self P q₀
  let rest := S.erase q₀
  have hrcard : rest.card = S.card - 1 := Finset.card_erase_of_mem hq₀
  have hrest_ne : rest.Nonempty := Finset.card_pos.mp (by omega)
  have hsplit :
      1 + ∑ q ∈ rest, Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D) =
        ∑ q ∈ S, Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D) := by
    rw [← h0_succ]
    exact Finset.add_sum_erase S
      (fun q => Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D)) hq₀
  have hsub : ∑ q ∈ rest, Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D) ≤
      ((Fintype.card R - 1 : ℕ) : ℝ≥0) := by
    have hle1 := NNReal.coe_le_coe.mpr (hsplit.trans_le (sum_succ_img_le_card_rand P hcorr hF q₀))
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast, Nat.cast_sub h1R, Nat.cast_one]
    have hle1' : (1 : ℝ) + ((∑ q ∈ rest,
        Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D) : ℝ≥0) : ℝ) ≤
        Fintype.card R := by
      simpa using hle1
    linarith
  have hsne : ((S.card - 1 : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_rest :
      ∑ q ∈ rest, Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D) ≤
      (rest.card : ℝ≥0) * (((Fintype.card R - 1 : ℕ) : ℝ≥0) / ((S.card - 1 : ℕ) : ℝ≥0)) := by
    calc ∑ q ∈ rest, Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q)).bind D)
        ≤ ((Fintype.card R - 1 : ℕ) : ℝ≥0) := hsub
      _ = (rest.card : ℝ≥0) * (((Fintype.card R - 1 : ℕ) : ℝ≥0) / ((S.card - 1 : ℕ) : ℝ≥0)) := by
          rw [hrcard, mul_div_cancel₀ _ hsne]
  obtain ⟨q₁, hq₁_rest, hq₁_le⟩ := Finset.exists_le_of_sum_le_card_mul hrest_ne hsum_rest
  refine ⟨q₁, Finset.mem_of_mem_erase hq₁_rest, Finset.ne_of_mem_erase hq₁_rest, ?_⟩
  rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_sub (Nat.cast_le.mpr hR.le),
    NNReal.coe_sub (Nat.one_le_cast.mpr h1S.le), NNReal.coe_one, NNReal.coe_natCast,
    NNReal.coe_natCast]
  have hs1 : (1 : ℝ) < S.card := by exact_mod_cast h1S
  have hrew : ((S.card : ℝ) - Fintype.card R) / ((S.card : ℝ) - 1) =
      1 - ((Fintype.card R - 1 : ℕ) : ℝ) / ((S.card - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub h1R, Nat.cast_sub h1S.le, Nat.cast_one]
    field_simp [show (S.card : ℝ) - 1 ≠ 0 by linarith]
    ring
  have hq₁_real :
      (Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q₁)).bind D) : ℝ) ≤
        ((Fintype.card R - 1 : ℕ) : ℝ) / ((S.card - 1 : ℕ) : ℝ) := by
    simpa only [NNReal.coe_div, NNReal.coe_natCast] using NNReal.coe_le_coe.mpr hq₁_le
  rw [hrew]
  exact Game.sub_le_coe_advantage_of_le (by rw [h0_succ, NNReal.coe_one]) hq₁_real

/-- Concrete `Game.IndistinguishableWithin` refutation below `(S.card - |R|) / (S.card - 1)` for
any abstract `Within` admitting the hardwired `|R|`-tuple distinguisher `psmImageDistinguisher`
(`hw`), without an encoded TM/Word-RAM runtime or description-size certificate. -/
theorem not_foolingSet_indistinguishableWithin_of_card_rand_lt {Resource : Type*}
    {X M : Fin 2 → Type} {R Y : Type} [Fintype R] [DecidableEq (∀ i : Fin 2, M i)]
    (P : ℕ → PSMScheme (Fin 2) X M R Y) (f : (∀ i, X i) → Y) (n : ℕ)
    (hcorr : (P n).IsCorrect f) {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S)
    {q₀ : X 0 × X 1} (hq₀ : q₀ ∈ S) (hR : Fintype.card R < S.card)
    (Within : ℕ → Resource → (∀ _k, (∀ i, M i) → Game) → Prop) (r : Resource)
    (hw : Within n r fun _ m =>
      ProbComp.eval (psmImageDistinguisher
        (Finset.univ.image ((P n).msg ((piFinTwoEquiv X).symm q₀))) m))
    (ε : ℕ → Resource → ℝ≥0)
    (hε : ε n r < (S.card - Fintype.card R : ℝ≥0) / (S.card - 1 : ℝ≥0)) :
    ∃ q₁ ∈ S, q₁ ≠ q₀ ∧
      ¬ Game.IndistinguishableWithin
        (psmMsgGame P (fun _ => (piFinTwoEquiv X).symm q₀)
          (fun _ => (piFinTwoEquiv X).symm q₁) false)
        (psmMsgGame P (fun _ => (piFinTwoEquiv X).symm q₀)
          (fun _ => (piFinTwoEquiv X).symm q₁) true)
        Within ε := by
  obtain ⟨q₁, hq₁, hne, hadv⟩ :=
    (P n).exists_foolingSet_advantage_ge_of_card_rand_lt hcorr hF hq₀ hR
  refine ⟨q₁, hq₁, hne, Game.IndistinguishableWithin.not_of_lt n r _ hw ?_⟩
  simpa only [psmMsgGame, Bool.false_eq_true, ↓reduceIte] using hε.trans_le hadv

/-- **Concentrated-Randomness Lower Bound**: for any randomness outcome `r₀` with mass
`w := (P.randDist r₀).toNNReal` on an `IsCorrect` 2-party PSM having two fooling points `q₀ ≠ q₁`,
`psmPointDistinguisher` achieves distinguishing advantage at least `2 * w - 1`. -/
theorem PSMScheme.foolingSet_advantage_ge_of_rand_ge {X M : Fin 2 → Type*} {R Y : Type*}
    [DecidableEq (∀ i : Fin 2, M i)] (P : PSMScheme (Fin 2) X M R Y) {f : (∀ i, X i) → Y}
    (hcorr : P.IsCorrect f) {c : Y} {S : Finset (X 0 × X 1)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv X).symm (a, b))) c S)
    {q₀ q₁ : X 0 × X 1} (hq₀ : q₀ ∈ S) (hq₁ : q₁ ∈ S) (hne : q₀ ≠ q₁) (r₀ : R) :
    2 * (P.randDist r₀).toNNReal - 1 ≤
      Game.advantage
        ((P.msgDist ((piFinTwoEquiv X).symm q₀)).bind
          (fun m => ProbComp.eval
            (psmPointDistinguisher (P.msg ((piFinTwoEquiv X).symm q₀) r₀) m)))
        ((P.msgDist ((piFinTwoEquiv X).symm q₁)).bind
          (fun m => ProbComp.eval
            (psmPointDistinguisher (P.msg ((piFinTwoEquiv X).symm q₀) r₀) m))) := by
  classical
  let mStar := P.msg ((piFinTwoEquiv X).symm q₀) r₀
  let D : (∀ i : Fin 2, M i) → Game := fun m => ProbComp.eval (psmPointDistinguisher mStar m)
  have heval (x : ∀ i : Fin 2, X i) :
      ((P.msgDist x).bind D) true = P.msgDist x mStar := by
    simp [D, psmPointDistinguisher, ProbComp.eval_pure]
  have hpt0 : P.randDist r₀ ≤ P.msgDist ((piFinTwoEquiv X).symm q₀) mStar := by
    rw [PSMScheme.msgDist, PMF.map_apply]
    simpa [mStar] using le_tsum (fun r =>
      if mStar = P.msg ((piFinTwoEquiv X).symm q₀) r then P.randDist r else 0) r₀
  have hp0 : (P.randDist r₀).toNNReal ≤
      Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q₀)).bind D) := by
    have h0 := hpt0
    rw [← heval] at h0
    ennreal_to_nnreal [Game.succProbability] using h0
  have hp1_enn : P.randDist r₀ + ((P.msgDist ((piFinTwoEquiv X).symm q₁)).bind D) true ≤ 1 := by
    have hsum := P.foolingSet_sum_msgDist_le_one hcorr hF mStar
    have hsub : {q₀, q₁} ⊆ S :=
      Finset.insert_subset_iff.mpr ⟨hq₀, Finset.singleton_subset_iff.mpr hq₁⟩
    have h2 : P.msgDist ((piFinTwoEquiv X).symm q₀) mStar +
        P.msgDist ((piFinTwoEquiv X).symm q₁) mStar ≤ 1 := by
      have hle := Finset.sum_le_sum_of_subset
        (f := fun q => P.msgDist ((piFinTwoEquiv X).symm q) mStar) hsub
      simpa [Finset.sum_pair hne] using hle.trans hsum
    rw [heval]
    exact (add_le_add hpt0 le_rfl).trans h2
  have hp1_real : ((P.randDist r₀).toNNReal : ℝ) +
      (Game.succProbability ((P.msgDist ((piFinTwoEquiv X).symm q₁)).bind D) : ℝ) ≤ 1 := by
    ennreal_to_nnreal [Game.succProbability] at hp1_enn
    exact_mod_cast hp1_enn
  rcases le_or_gt (2 * (P.randDist r₀).toNNReal) 1 with hw | hw
  · rw [tsub_eq_zero_of_le hw]
    exact zero_le
  · rw [← NNReal.coe_le_coe, NNReal.coe_sub hw.le, NNReal.coe_mul, NNReal.coe_ofNat,
      NNReal.coe_one, show (2 : ℝ) * (P.randDist r₀).toNNReal - 1 =
        ((P.randDist r₀).toNNReal : ℝ) - (1 - ((P.randDist r₀).toNNReal : ℝ)) by ring]
    exact Game.sub_le_coe_advantage_of_le (NNReal.coe_le_coe.mpr hp0) (by linarith)

end FoolingLowerBounds

/-! ### 4. Protocol Randomness-Optimality Instantiations and Bias Tightness -/

section ProtocolLowerBounds

private theorem card_image_add_neg (G : Type*) [AddGroup G] [Fintype G] [DecidableEq G] :
    (Finset.univ.image fun g : G => (g, -g)).card = Fintype.card G :=
  (Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h).trans Finset.card_univ

/-- **Randomness Optimality of `fknAddPSM`**: any correct and perfectly private 2-party PSM for
group addition on `G` uses at least `Fintype.card G` randomness outcomes, matching `fknAddPSM G`
with `R = G`. -/
theorem add_card_rand_ge {G : Type*} [AddGroup G] [Fintype G] {M : Fin 2 → Type*} {R : Type*}
    [Fintype R] (P : PSMScheme (Fin 2) (fun _ => G) M R G)
    (hcorr : P.IsCorrect (fun x => x 0 + x 1))
    (hpriv : P.IsPerfectlyPrivate (fun x => x 0 + x 1)) :
    Fintype.card G ≤ Fintype.card R := by
  classical
  have hle := P.foolingSet_card_rand_le hcorr hpriv (isFoolingSet_add (Finset.univ : Finset G))
  simpa only [card_image_add_neg] using hle

/-- **Message-Space Lower Bound for Group Addition**: any `IsCorrect` 2-party PSM for addition on
`G` satisfies `Fintype.card G ^ 2 ≤ Fintype.card (∀ i : Fin 2, M i)`. -/
theorem add_card_msg_ge {G : Type*} [AddGroup G] [Fintype G] {M : Fin 2 → Type*} {R : Type*}
    [∀ i : Fin 2, Fintype (M i)] (P : PSMScheme (Fin 2) (fun _ => G) M R G)
    (hcorr : P.IsCorrect (fun x => x 0 + x 1)) :
    Fintype.card G ^ 2 ≤ Fintype.card (∀ i : Fin 2, M i) := by
  classical
  have hle := P.foolingSet_card_msg_le hcorr (isFoolingSet_add (Finset.univ : Finset G))
  simpa only [card_image_add_neg] using hle

/-- **Randomness Lower Bound for Equality**: any correct and perfectly private 2-party PSM for
`equality` on `α` requires `Fintype.card α ≤ Fintype.card R`. -/
theorem equality_card_rand_ge {α : Type*} [Fintype α] [DecidableEq α] {M : Fin 2 → Type*}
    {R : Type*} [Fintype R] (P : PSMScheme (Fin 2) (fun _ => α) M R Bool)
    (hcorr : P.IsCorrect (fun x => equality (x 0) (x 1)))
    (hpriv : P.IsPerfectlyPrivate (fun x => equality (x 0) (x 1))) :
    Fintype.card α ≤ Fintype.card R := by
  have hF : IsFoolingSet (fun a b => equality (((piFinTwoEquiv (fun _ => α)).symm (a, b)) 0)
      (((piFinTwoEquiv (fun _ => α)).symm (a, b)) 1)) true
      (Finset.univ.image fun a : α => (a, a)) :=
    isFoolingSet_equality Finset.univ
  have hle := P.foolingSet_card_rand_le hcorr hpriv hF
  have hcard : (Finset.univ.image fun a : α => (a, a)).card = Fintype.card α :=
    (Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h).trans Finset.card_univ
  rwa [hcard] at hle

/-- **Randomness-Space Lower Bound for `n`-Bit Disjointness**: any correct and perfectly private
2-party PSM for `n`-bit set disjointness requires at least `2 ^ n` shared randomness outcomes
(`n` random bits). -/
theorem disjointness_card_rand_ge {n : ℕ} {M : Fin 2 → Type*} {R : Type*} [Fintype R]
    (P : PSMScheme (Fin 2) (fun _ => BitString n) M R Bool)
    (hcorr : P.IsCorrect (fun x => disjointness (x 0) (x 1)))
    (hpriv : P.IsPerfectlyPrivate (fun x => disjointness (x 0) (x 1))) :
    2 ^ n ≤ Fintype.card R := by
  have hF : IsFoolingSet (fun a b => disjointness
      (((piFinTwoEquiv (fun _ => BitString n)).symm (a, b)) 0)
      (((piFinTwoEquiv (fun _ => BitString n)).symm (a, b)) 1)) true
      (Finset.univ.image fun x : BitString n => (x, fun i => !x i)) :=
    isFoolingSet_disjointness Finset.univ
  have hle := P.foolingSet_card_rand_le hcorr hpriv hF
  have hcard : (Finset.univ.image fun x : BitString n => (x, fun i => !x i)).card = 2 ^ n :=
    (Finset.card_image_of_injective _ fun _ _ h => congrArg Prod.fst h).trans
      (Finset.card_univ.trans BitString.card)
  rwa [hcard] at hle

/-- Any correct and perfectly private 2-party PSM for Boolean `AND` requires at least `2`
shared randomness outcomes. -/
theorem and_card_rand_ge {M : Fin 2 → Type*} {R : Type*} [Fintype R]
    (P : PSMScheme (Fin 2) (fun _ => Bool) M R Bool)
    (hcorr : P.IsCorrect (fun x => x 0 && x 1))
    (hpriv : P.IsPerfectlyPrivate (fun x => x 0 && x 1)) :
    2 ≤ Fintype.card R :=
  P.foolingSet_card_rand_le hcorr hpriv isFoolingSet_boolAnd

/-- **Kilian Monoid-Program Fooling-Set Bound (Correctness Only)**: any `IsCorrect`
`kilianMonoidPSM Q σ` for a 2-party function with fooling set `S` satisfies
`S.card ≤ (Fintype.card G) ^ (Q.toList.length / 2)` (hence also `≤ |G| ^ (Q.toList.length - 1)`),
derived from per-party message bounds without assuming privacy. -/
theorem kilianMonoidPSM_foolingSet_card_le {α G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (Q : MonoidProgram (Fin 2) α G) (σ : G) {f : (Fin 2 → α) → Bool}
    (hcorr : (kilianMonoidPSM Q σ).IsCorrect f) {c : Bool} {S : Finset (α × α)}
    (hF : IsFoolingSet (fun a b => f ((piFinTwoEquiv (fun _ => α)).symm (a, b))) c S) :
    S.card ≤ Fintype.card G ^ (Q.toList.length / 2) := by
  let n₀ := Fintype.card {j : Fin Q.toList.length // (Q.toList[j]).var = 0}
  let n₁ := Fintype.card {j : Fin Q.toList.length // (Q.toList[j]).var = 1}
  have hlen : n₀ + n₁ = Q.toList.length := by
    simpa [n₀, n₁, Fin.sum_univ_two, Fintype.card_sigma] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv
        (fun j : Fin Q.toList.length => (Q.toList[j]).var))
  have hb (i : Fin 2) :
      S.card ≤
        Fintype.card G ^ Fintype.card {j : Fin Q.toList.length // (Q.toList[j]).var = i} := by
    simpa [kilianMonoidPSM, KilianMsg, Fintype.card_fun] using
      (kilianMonoidPSM Q σ).foolingSet_card_enc_le hcorr hF i
  rcases le_total n₀ n₁ with h01 | h10
  · exact (hb 0).trans (Nat.pow_le_pow_right Fintype.card_pos (by omega))
  · exact (hb 1).trans (Nat.pow_le_pow_right Fintype.card_pos (by omega))

end ProtocolLowerBounds

section BiasTightnessAndKeyShortage

private theorem fknAddPSM_withRandDist_fst_eq {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (μ : PMF G) (r₀ a : G) :
    ((((fknAddPSM G).withRandDist μ).msgDist ![a, -a]).bind fun m : Fin 2 → G =>
      ProbComp.eval (pure (decide (m 0 = r₀)) : ProbComp Bool)) true = μ (r₀ - a) := by
  change ((μ.map ((fknAddPSM G).msg ![a, -a])).bind
    fun m => ProbComp.eval (pure (decide (m 0 = r₀)) : ProbComp Bool)) true = μ (r₀ - a)
  rw [PMF.bind_map, PMF.bind_apply, tsum_eq_single (r₀ - a)]
  · simp [PSMScheme.msg, fknAddPSM, add_sub_cancel]
  · intro r hr
    have hneq : a + r ≠ r₀ := fun h => hr (eq_sub_of_add_eq' h)
    simp [PSMScheme.msg, fknAddPSM, hneq]

/-- **Exact Linear Bias Tightness on `fknAddPSM`**: mixing point mass `r₀` with weight `ch true`
into `PMF.uniformOfFintype G` via `mixWith ch (PMF.pure r₀)` (within `CloseTo` distance `ch true`)
gives exact distinguishing advantage `(ch true).toNNReal` between `![0, 0]` and `![g, -g]` whenever
`g ≠ 0` (tight within factor `2` of the `2 * ρ` upper bound of
`psmMsg_indistinguishableWithin_withRandDist`). -/
theorem advantage_fknAddPSM_mixWith {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ch : PMF Bool) (r₀ g : G) (hg : g ≠ 0) :
    let S := (fknAddPSM G).withRandDist (mixWith ch (PMF.pure r₀) (PMF.uniformOfFintype G))
    let D : (Fin 2 → G) → Game := fun m => ProbComp.eval (pure (decide (m 0 = r₀)) : ProbComp Bool)
    Game.advantage ((S.msgDist ![0, 0]).bind D) ((S.msgDist ![g, -g]).bind D) =
      (ch true).toNNReal := by
  intro S D
  have hne : r₀ - g ≠ r₀ := fun h => hg (by simpa using congrArg (fun z => r₀ - z) h)
  have hmix (x : G) : mixWith ch (PMF.pure r₀) (PMF.uniformOfFintype G) x =
      ch true * (if x = r₀ then 1 else 0) + ch false * (Fintype.card G : ℝ≥0∞)⁻¹ := by
    rw [mixWith, PMF.bind_apply, tsum_bool]
    simp [PMF.pure_apply, PMF.uniformOfFintype_apply, add_comm]
  have hp0 : Game.succProbability ((S.msgDist ![0, 0]).bind D) =
      (ch true).toNNReal + (ch false).toNNReal * (Fintype.card G : ℝ≥0)⁻¹ := by
    have heval := fknAddPSM_withRandDist_fst_eq
      (mixWith ch (PMF.pure r₀) (PMF.uniformOfFintype G)) r₀ 0
    rw [neg_zero, sub_zero, hmix, ite_eq_left rfl, mul_one] at heval
    ennreal_to_nnreal [Game.succProbability] using heval
  have hp1 : Game.succProbability ((S.msgDist ![g, -g]).bind D) =
      (ch false).toNNReal * (Fintype.card G : ℝ≥0)⁻¹ := by
    have heval := fknAddPSM_withRandDist_fst_eq
      (mixWith ch (PMF.pure r₀) (PMF.uniformOfFintype G)) r₀ g
    rw [hmix, ite_eq_right hne, mul_zero, zero_add] at heval
    ennreal_to_nnreal [Game.succProbability] using heval
  rw [Game.advantage, hp0, hp1, NNReal.nnDist_eq]
  have hle : (ch false).toNNReal * (Fintype.card G : ℝ≥0)⁻¹ ≤
      (ch true).toNNReal + (ch false).toNNReal * (Fintype.card G : ℝ≥0)⁻¹ := le_add_self
  rw [tsub_eq_zero_of_le hle, max_eq_left zero_le, add_tsub_cancel_right]

/-- Concrete `Game.IndistinguishableWithin` refutation below `(ch true).toNNReal` for `mixWith ch`
on `fknAddPSM G`, holding for any abstract `Within` admitting `fun m => pure (decide (m 0 = r₀))`
(`hw`) without an encoded TM/Word-RAM runtime or description-size certificate. -/
theorem not_fknAddPSM_mixWith_indistinguishableWithin_lt {Resource : Type*}
    (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (ch : PMF Bool) (r₀ g : G) (hg : g ≠ 0)
    (Within : ℕ → Resource → (∀ _n, (Fin 2 → G) → Game) → Prop) (ε : ℕ → Resource → ℝ≥0)
    (n : ℕ) (r : Resource)
    (hw : Within n r fun _ m => ProbComp.eval (pure (decide (m 0 = r₀)) : ProbComp Bool))
    (hε : ε n r < (ch true).toNNReal) :
    ¬ Game.IndistinguishableWithin
      (psmMsgGame (fun _ => (fknAddPSM G).withRandDist
        (mixWith ch (PMF.pure r₀) (PMF.uniformOfFintype G)))
        (fun _ => ![0, 0]) (fun _ => ![g, -g]) false)
      (psmMsgGame (fun _ => (fknAddPSM G).withRandDist
        (mixWith ch (PMF.pure r₀) (PMF.uniformOfFintype G)))
        (fun _ => ![0, 0]) (fun _ => ![g, -g]) true)
      Within ε :=
  Game.IndistinguishableWithin.not_of_lt n r _ hw (by
    simpa only [psmMsgGame, Bool.false_eq_true, ↓reduceIte,
      advantage_fknAddPSM_mixWith ch r₀ g hg] using hε)

/-- Punctured uniform randomness (omitting `r₀` from `G`, `g ≠ 0`) gives exact distinguishing
advantage `((Fintype.card G - 1 : ℕ) : ℝ≥0)⁻¹` on `fknAddPSM G` between `![0, 0]` and `![g, -g]`,
attaining the factor-`2` bound `2 * |G|⁻¹ = 1` at `|G| = 2`. -/
theorem advantage_fknAddPSM_erase_uniform {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (r₀ g : G) (hg : g ≠ 0)
    (hne : (Finset.univ.erase r₀).Nonempty := ⟨r₀ - g, Finset.mem_erase.mpr
      ⟨fun h => hg (by simpa using congrArg (fun z => r₀ - z) h), Finset.mem_univ _⟩⟩) :
    let S := (fknAddPSM G).withRandDist (PMF.uniformOfFinset (Finset.univ.erase r₀) hne)
    let D : (Fin 2 → G) → Game := fun m => ProbComp.eval (pure (decide (m 0 = r₀)) : ProbComp Bool)
    Game.advantage ((S.msgDist ![0, 0]).bind D) ((S.msgDist ![g, -g]).bind D) =
      ((Fintype.card G - 1 : ℕ) : ℝ≥0)⁻¹ := by
  intro S D
  have hne_rg : r₀ - g ≠ r₀ := fun h => hg (by simpa using congrArg (fun z => r₀ - z) h)
  have h0 : ((S.msgDist ![0, 0]).bind D) true = 0 := by
    have heval :=
      fknAddPSM_withRandDist_fst_eq (PMF.uniformOfFinset (Finset.univ.erase r₀) hne) r₀ 0
    simpa [S, D, PMF.uniformOfFinset_apply] using heval
  have h1 : ((S.msgDist ![g, -g]).bind D) true = ((Fintype.card G - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have heval :=
      fknAddPSM_withRandDist_fst_eq (PMF.uniformOfFinset (Finset.univ.erase r₀) hne) r₀ g
    have hmem : r₀ - g ∈ Finset.univ.erase r₀ := Finset.mem_erase.mpr ⟨hne_rg, Finset.mem_univ _⟩
    simpa [S, D, PMF.uniformOfFinset_apply, hmem,
      Finset.card_erase_of_mem (Finset.mem_univ r₀)] using heval
  have h1' : Game.succProbability ((S.msgDist ![g, -g]).bind D) =
      ((Fintype.card G - 1 : ℕ) : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability] using h1
  have h0' : Game.succProbability ((S.msgDist ![0, 0]).bind D) = 0 := by
    ennreal_to_nnreal [Game.succProbability] using h0
  rw [Game.advantage, h0', h1', NNReal.nnDist_eq, tsub_eq_zero_of_le zero_le, tsub_zero,
    max_eq_right zero_le]

/-- **Shannon Key-Shortage Lift to 1-Party PSM**: whenever `|K| < |M|` for a deterministic
Shannon cipher `(enc, dec)` (`∀ k, LeftInverse (dec k) (enc k)`), any starting message `m₀`
determines `m₁ ≠ m₀` and `c₀` such that `psmPointDistinguisher (fun _ => c₀)` separates
`m₀` from `m₁` in `psmOfEncScheme (ProbComp.eval sampleKey) enc` with advantage at least
`(Fintype.card K : ℝ≥0)⁻¹` (reusing
`PerfectSecrecy.exists_keyShortageDistinguisher_advantage_ge`). -/
theorem exists_psmOfEncScheme_advantage_ge {K M C : Type}
    [Fintype K] [Fintype M] [DecidableEq C]
    (enc : K → M → C) (dec : K → C → M) (hdec : ∀ k, Function.LeftInverse (dec k) (enc k))
    (hcard : Fintype.card K < Fintype.card M) (sampleKey : ProbComp K) (m₀ : M) :
    ∃ m₁ : M, ∃ c₀ : C, m₁ ≠ m₀ ∧
      (Fintype.card K : ℝ≥0)⁻¹ ≤
        Game.advantage
          (((psmOfEncScheme (ProbComp.eval sampleKey) enc).msgDist (fun _ => m₀)).bind
            (fun m => ProbComp.eval (psmPointDistinguisher (fun _ => c₀) m)))
          (((psmOfEncScheme (ProbComp.eval sampleKey) enc).msgDist (fun _ => m₁)).bind
            (fun m => ProbComp.eval (psmPointDistinguisher (fun _ => c₀) m))) := by
  obtain ⟨k₀, _⟩ := (ProbComp.eval sampleKey).support_nonempty
  have : Nonempty K := ⟨k₀⟩
  obtain ⟨m₁, c₀, hm₁, _, hadv⟩ :=
    PerfectSecrecy.exists_keyShortageDistinguisher_advantage_ge
      enc dec hdec hcard sampleKey (fun _ _ => true) m₀
  refine ⟨m₁, c₀, hm₁, ?_⟩
  have hbit (b : Bool) :
      ((psmOfEncScheme (ProbComp.eval sampleKey) enc).msgDist
          (fun _ => if b then m₁ else m₀)).bind
          (fun m => ProbComp.eval (psmPointDistinguisher (fun _ => c₀) m)) =
        ProbComp.eval ((Cipher.ofPure enc dec).oneTimeExperiment sampleKey (fun _ _ => true)
          (PerfectSecrecy.keyShortageDistinguisher m₀ m₁ c₀) b) := by
    cases b <;>
    · simp only [PSMScheme.msgDist, psmOfEncScheme, psmPointDistinguisher, ProbComp.eval_pure,
        Cipher.oneTimeExperiment, Cipher.ofPure, PerfectSecrecy.keyShortageDistinguisher,
        lrExperiment, ProbComp.eval_bind, MessagePair.select_false, MessagePair.select_true,
        Bool.false_eq_true, ↓reduceIte, PMF.pure_bind, PMF.bind_map]
      refine congrArg (ProbComp.eval sampleKey).bind (funext fun k => ?_)
      exact congrArg PMF.pure (decide_eq_decide.mpr (by simp [PSMScheme.msg, _root_.funext_iff]))
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    (hbit false).symm ▸ (hbit true).symm ▸ hadv rfl

end BiasTightnessAndKeyShortage

end Cslib.Crypto.Protocols.MPC
