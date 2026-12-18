/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.OneWay.Control
public import CslibFrontier.Crypto.Computational.OneWay.WeakNotStrong
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Probability.Collision
import CslibFrontier.Crypto.Computational.OneWay.Collision
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PolyTime

/-!
# Concrete Game-Based Bounds, Separations, and Lifts for One-Way Functions

Unconditional quantitative separation and collision barriers together with shared finite-control
(`Cslib.Crypto.WithinInversionControl` from `OneWay.Control`) recovery and `OneWayEasyHalf`
lifts over `CslibFrontier/Crypto/Computational/OneWay/`:

* **Weak one-way finite-control recovery:** `weakOneWayAt_of_controlWithin` and
  `weakOneWay_of_controlWithin` complement `Cslib.Crypto.oneWay_of_controlWithin`
  (`OneWay.Control`).
* **Weak-vs-strong separation (`OneWay.WeakNotStrong`, [Goldreich2007DraftR4], Ex. 7.3):**
  `not_succWithin_inversionGame_easyHalf` refutes `Game.SuccWithin` below `2⁻¹` on `easyHalf f`
  for every `f`, while `OneWayEasyHalf.exists_withinControlProfile_tailInverter`,
  `OneWayEasyHalf.easyHalf_succWithin_of_controlWithin` (via `ControlTime.wrapControlProfile`),
  and `OneWayEasyHalf.easyHalf_weakOneWay_of_controlWithin` lift `WithinInversionControl` security
  of `f` to `easyHalf f`.
* **Output collision barrier (`OneWay.Collision`):**
  `not_succWithin_inversionGame_of_lt_collisionProbability` refutes `Game.SuccWithin` strictly below
  `PMF.collisionProbability ((BitString.uniformList n).map f)` against blind uniform guessing.
* **Parameter-indexed family inversion (`OneWayReindex`):**
  `OneWayReindex.familyInversion_negligible_of_controlWithin` lifts finite-control bounds on
  `familyInversionGame` to `IsPPT` negligibility, while
  `OneWayReindex.unboundedBlockPreimageInverter` (`@[expose]`d, computable when `m` and `core` are)
  achieves exact `= 1` success on `familyInversionGame` (`m`, `core` arbitrary functions; no
  machine or control-time witness is proved here) against any `Within` predicate admitting blind
  exhaustive `2 ^ (m n)` enumeration (showing why concrete `Game.SuccWithin` bounds fail unless
  runtime `B.profile` is polynomially bounded; `WithinInversionControl` itself places no polynomial
  restriction on `B.profile`).

## Main definitions

* `Cslib.Crypto.OneWayReindex.unboundedBlockPreimageInverter`: computable exhaustive preimage-search
  inverter over `BitString.enumList (m n)`.

## Main results

* `Cslib.Crypto.weakOneWayAt_of_controlWithin`,
  `Cslib.Crypto.weakOneWay_of_controlWithin`: finite-control weak one-way recovery bridges.
* `Cslib.Crypto.OneWayEasyHalf.exists_withinControlProfile_tailInverter`,
  `Cslib.Crypto.OneWayEasyHalf.easyHalf_succWithin_of_controlWithin`,
  `Cslib.Crypto.OneWayEasyHalf.easyHalf_weakOneWay_of_controlWithin`,
  `Cslib.Crypto.not_succWithin_inversionGame_easyHalf`: finite-control lift and unconditional
  `2⁻¹` barrier for `easyHalf`.
* `Cslib.Crypto.not_succWithin_inversionGame_of_lt_collisionProbability`: unconditional
  collision-probability inversion barrier.
* `Cslib.Crypto.OneWayReindex.familyInversion_negligible_of_controlWithin`,
  `Cslib.Crypto.OneWayReindex.succProbability_familyInversion_unbounded_eq_one`: finite-control
  recovery and exhaustive-search exact `= 1` break for `OneWayReindex.familyInversionGame`.

## References

* [O. Goldreich, *Computational Complexity: A Conceptual Perspective*][Goldreich2007DraftR4],
  Exercise 7.3 (`r4.pdf`).
-/

public section

namespace Cslib.Crypto

open Filter Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

section WeakRecovery

/-- Recover asymptotic `WeakOneWayAt f α` from finite-control `WithinInversionControl` bounds
staying strictly below `1 - α n` eventually on every polynomially bounded step profile. -/
theorem weakOneWayAt_of_controlWithin {f : List Bool → List Bool} {α : ℕ → ℝ}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits)
    (hsec : Game.SuccWithin (fun adversary n => ProbComp.eval (inversionGame f adversary n))
      WithinInversionControl ε)
    (hlt : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∀ᶠ n in atTop, (ε n B : ℝ) < 1 - α n) :
    WeakOneWayAt f α := by
  refine ⟨hf, fun adversary hadv => ?_⟩
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  filter_upwards [hlt B hB] with n hn
  exact (NNReal.coe_le_coe.mpr (hsec n B adversary (hw n))).trans_lt hn

/-- Recover asymptotic `WeakOneWay f` from non-strict finite-control `WithinInversionControl`
bounds at most `1 - 1 / q(n)` eventually on every polynomially bounded step profile. -/
theorem weakOneWay_of_controlWithin {f : List Bool → List Bool}
    {q : Polynomial ℕ} {ε : ℕ → ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits) (hq : ∀ n, 0 < q.eval n)
    (hsec : Game.SuccWithin (fun adversary n => ProbComp.eval (inversionGame f adversary n))
      WithinInversionControl ε)
    (hle : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∀ᶠ n in atTop, (ε n B : ℝ) ≤ 1 - 1 / ((q.eval n : ℕ) : ℝ)) :
    WeakOneWay f := by
  refine WeakOneWay.of_le hf hq fun adversary hadv => ?_
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  filter_upwards [hle B hB] with n hn
  exact (NNReal.coe_le_coe.mpr (hsec n B adversary (hw n))).trans hn

end WeakRecovery

section WeakNotStrong

/-- Uniform finite-control reduction certificate for `OneWayEasyHalf.tailInverter` via
`ControlTime.wrapControlProfile`: fixed reduction overheads `(kGlue, sGlue, c, d)` independent of
`B`, `adversary`, and `n` lift `WithinInversionControl (n + 1) B adversary` to
`WithinInversionControl n (wrapControlProfile kGlue sGlue c d B) (tailInverter adversary)`. -/
theorem OneWayEasyHalf.exists_withinControlProfile_tailInverter :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Inverter),
        WithinInversionControl (n + 1) B adversary →
        WithinInversionControl n (wrapControlProfile kGlue sGlue c d B)
          (OneWayEasyHalf.tailInverter adversary) := by
  let prep : ℕ × List Bool → ℕ × List Bool := fun p => (p.1 + 1, false :: p.2)
  have hprep : ComputableInPolyTime prep (encProd encUnary encBits) (encProd encUnary encBits) := by
    unfold prep
    polytime
  have hpost : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2.tail)
      (encProd (encProd encUnary encBits) encBits) encBits :=
    ComputableInPolyTime.bitsTail.comp (.snd _ _)
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ := exists_withinControlProfile_wrap hprep hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun n B adversary hadv => ?_⟩
  exact (hwrap n B (fun x => adversary x.1 x.2) hadv).congr fun a => by
    simp [OneWayEasyHalf.tailInverter, prep, ProbComp.eval_map, PMF.map]

/-- Concrete finite-control bound for `OneWayEasyHalf.easyHalf f`: fixed overheads
`(kGlue, sGlue, c, d)` lift every `(WithinInversionControl, ε)` inversion bound on `f` to a
`Game.SuccWithin` bound `2⁻¹ + 2⁻¹ * ε n (wrapControlProfile kGlue sGlue c d B)` on
`inversionGame (easyHalf f)` at length `n + 1`. -/
theorem OneWayEasyHalf.easyHalf_succWithin_of_controlWithin :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ {f : List Bool → List Bool} {ε : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
          WithinInversionControl ε →
        Game.SuccWithin
          (fun adv n => ProbComp.eval (inversionGame (OneWayEasyHalf.easyHalf f) adv (n + 1)))
          (fun n => WithinInversionControl (n + 1))
          (fun n B => (2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ * ε n (wrapControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hmap⟩ :=
    OneWayEasyHalf.exists_withinControlProfile_tailInverter
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun {f} {ε} hsec => ?_⟩
  simpa only [add_comm] using hsec.of_reduction OneWayEasyHalf.tailInverter
    (fun _ => wrapControlProfile kGlue sGlue c d) (fun _ _ => (2 : ℝ≥0)⁻¹)
    (fun _ _ => (2 : ℝ≥0)⁻¹) hmap fun n _ adv _ => by
      have hle := OneWayEasyHalf.succProbability_inversionGame_succ_le f adv n
      refine NNReal.coe_le_coe.mp (hle.trans_eq ?_)
      push_cast
      have h2 : (2 : ℝ)⁻¹ = 1 / 2 := (one_div 2).symm
      rw [h2, add_comm]

/-- Asymptotic `WeakOneWay (OneWayEasyHalf.easyHalf f)` recovered from finite-control security of
`f` at most `1 / 2` along every polynomially bounded step profile. -/
theorem OneWayEasyHalf.easyHalf_weakOneWay_of_controlWithin {f : List Bool → List Bool}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hf : ComputableInPolyTime f encBits encBits)
    (hsec : Game.SuccWithin (fun adv n => ProbComp.eval (inversionGame f adv n))
      WithinInversionControl ε)
    (hle : ∀ B : ControlProfile, PolynomiallyBounded B.profile →
      ∀ᶠ n in atTop, (ε n B : ℝ) ≤ 1 / 2) :
    WeakOneWay (OneWayEasyHalf.easyHalf f) := by
  refine WeakOneWay.of_le (OneWayEasyHalf.computableInPolyTime_easyHalf hf)
    (fun _ => by simp : ∀ n, 0 < (Polynomial.C 4).eval n) fun adversary hadv => ?_
  obtain ⟨kGlue, sGlue, c, d, _, _, hlift⟩ :=
    OneWayEasyHalf.easyHalf_succWithin_of_controlWithin
  have hsucc := hlift hsec
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (hle (wrapControlProfile kGlue sGlue c d B) (polynomiallyBounded_wrapSteps hB))
  filter_upwards [eventually_ge_atTop (m + 1)] with N hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hbound := NNReal.coe_le_coe.mpr (hsucc n B adversary (hw (n + 1)))
  simp only [Polynomial.eval_C, Nat.cast_ofNat]
  push_cast at hbound
  have hle_n : (↑(ε n (wrapControlProfile kGlue sGlue c d B)) : ℝ) ≤ 1 / 2 := hm n (by omega)
  have h2 : (2 : ℝ)⁻¹ = 1 / 2 := (one_div 2).symm
  exact hbound.trans (by linarith)

/-- Unconditional weak-vs-strong separation barrier ([Goldreich2007DraftR4], Ex. 7.3): for every
`f`, returning the challenge inverts `OneWayEasyHalf.easyHalf f` at length `n + 1` with probability
at least `2⁻¹`, refuting `Game.SuccWithin` whenever `ε n r₀ < 2⁻¹`. -/
theorem not_succWithin_inversionGame_easyHalf {Resource : Type*}
    (f : List Bool → List Bool)
    (Within : ℕ → Resource → Inverter → Prop) (ε : ℕ → Resource → ℝ≥0)
    {n : ℕ} {r₀ : Resource}
    (hWithin : Within n r₀ (fun _ image => pure image)) (hε : ε n r₀ < (2 : ℝ≥0)⁻¹) :
    ¬ Game.SuccWithin
        (fun adv m => ProbComp.eval (inversionGame (OneWayEasyHalf.easyHalf f) adv (m + 1)))
        Within ε := by
  intro hsucc
  have hle := hsucc n r₀ (fun _ image => pure image) hWithin
  have hge := OneWayEasyHalf.half_le_succProbability_inversionGame_id f n
  rw [one_div] at hge
  exact not_lt_of_ge (hge.trans hle) hε

end WeakNotStrong

section CollisionBarrier

/-- Output-collision lower-bound refutation: if `ε n r₀` lies strictly below the `n`-bit output
collision probability of `f` and `Within n r₀` admits blind uniform guessing
`fun m _ => BitString.sampleList m`, then `Game.SuccWithin` fails for `ε`. -/
theorem not_succWithin_inversionGame_of_lt_collisionProbability {Resource : Type*}
    (f : List Bool → List Bool) (Within : ℕ → Resource → Inverter → Prop)
    (ε : ℕ → Resource → ℝ≥0) {n : ℕ} {r₀ : Resource}
    (hWithin : Within n r₀ (fun m _ => BitString.sampleList m))
    (hε : (ε n r₀ : ℝ) < Probability.PMF.collisionProbability ((BitString.uniformList n).map f)) :
    ¬ Game.SuccWithin (fun adv m => ProbComp.eval (inversionGame f adv m)) Within ε := by
  intro hsucc
  have hle := NNReal.coe_le_coe.mpr (hsucc n r₀ (fun m _ => BitString.sampleList m) hWithin)
  rw [← output_collision_eq_inversion] at hle
  exact not_lt_of_ge hle hε

end CollisionBarrier

section FamilyInversion

namespace OneWayReindex

/-- Recover `Negligible` inversion probability in `OneWayReindex.familyInversionGame` for all
uniform strict-PPT inverters from finite-control `WithinInversionControl` bounds. -/
theorem familyInversion_negligible_of_controlWithin {m : ℕ → ℕ}
    {core : ℕ → List Bool → List Bool} {ε : ℕ → ControlProfile → ℝ≥0}
    (hsec : Game.SuccWithin
      (fun adversary n => ProbComp.eval (familyInversionGame m core adversary n))
      WithinInversionControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    ∀ adversary : Inverter, IsPPT encBits adversary →
      Negligible (fun n => Game.succProbability
        (ProbComp.eval (familyInversionGame m core adversary n))) := by
  intro adversary hadv
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadv
  exact negligible_of_le (hneg B hB) fun n => hsec n B adversary (hw n)

/-- Computable exhaustive `2 ^ (m n)` preimage-search inverter scanning `BitString.enumList (m n)`
for a preimage of `y` under `core n` (`m` and `core` are arbitrary functions, and the inverter is
Lean-computable when `m` and `core` are; no machine or control-time witness is proved here). -/
@[expose] def unboundedBlockPreimageInverter (m : ℕ → ℕ)
    (core : ℕ → List Bool → List Bool) : Inverter :=
  fun n y => pure (((BitString.enumList (m n)).filter fun x => core n x == y).headD [])

/-- **Exhaustive preimage-search break**: for arbitrary `m` and `core`,
`unboundedBlockPreimageInverter m core` achieves exact success probability `= 1` in
`OneWayReindex.familyInversionGame m core` at every parameter `n` (against any `Within` predicate
admitting this exhaustive search). -/
theorem succProbability_familyInversion_unbounded_eq_one
    (m : ℕ → ℕ) (core : ℕ → List Bool → List Bool) (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (familyInversionGame m core (unboundedBlockPreimageInverter m core) n)) = 1 := by
  refine Game.succProbability_eq_one_iff.mpr ?_
  unfold familyInversionGame unboundedBlockPreimageInverter
  simp only [ProbComp.eval_bind, BitString.eval_sampleList, ProbComp.eval_pure]
  refine (PMF.bind_congr_on_support _ _ _ fun X hX => ?_).trans
    (PMF.bind_const _ _)
  have hX_len : X.length = m n := BitString.length_of_mem_support_uniformList hX
  have hmem : X ∈ (BitString.enumList (m n)).filter (fun x => core n x == core n X) :=
    List.mem_filter.mpr ⟨BitString.mem_enumList.mpr hX_len, beq_self_eq_true _⟩
  cases hfilt : (BitString.enumList (m n)).filter (fun x => core n x == core n X) with
  | nil => simp [hfilt] at hmem
  | cons a l =>
    have ha : a ∈ (BitString.enumList (m n)).filter (fun x => core n x == core n X) := by
      simp [hfilt]
    have ha_len : a.length = m n := BitString.mem_enumList.mp (List.mem_filter.mp ha).1
    have ha_eq : core n a = core n X := beq_iff_eq.mp (List.mem_filter.mp ha).2
    simp [List.take_of_length_le ha_len.le, ha_eq]

end OneWayReindex

end FamilyInversion

end Cslib.Crypto
