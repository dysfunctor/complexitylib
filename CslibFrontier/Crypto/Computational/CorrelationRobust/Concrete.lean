/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.CorrelationRobust
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformBound
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.NormNum

/-!
# Concrete security, finite counting lower bounds, and batch separations for correlation robustness

Complements `Cslib.Crypto.CorrelationRobust` with information-theoretic and polynomial-time
impossibility results:

* `bruteForceAdversary` and `sub_le_advantage_bruteForceAdversary`: universal finite counting
  attack against arbitrary `H : Fin m → K → L`, achieving advantage at least `1 - |K| / |L| ^ m`
  and `1 - 2 ^ k / 2 ^ m` on `atLevel hash k m`.
* `bruteForceDistinguisher` and `exists_ppt_distinguisher_twoPow_ge`: explicit PPT realization at
  exponential batch size `m k = 2 ^ k` (using `ComputableInPolyTime.bitsEnumList_of_polyBounded`),
  establishing the impossibility of batch correlation robustness at `m k = 2 ^ k` for every
  polynomial-time hash.
* `shiftCoherentDistinguisher`, `isPPT_shiftCoherentDistinguisher`,
  `sub_le_advantage_shiftCoherentDistinguisher`, `not_correlationRobust_of_shiftCoherent`, and
  `not_correlationRobust_headD`: polynomial-time `IsPPT` attack breaking `𝔽₂`-affine /
  shift-coherent hashes (and `fun xs => xs.headD false` in particular) with advantage at least
  `1 - 2 / 2 ^ (m k)` at every level `k` where `hash` is shift-coherent; shift coherence at
  infinitely many levels refutes `CorrelationRobust`.
* `WithinCRControl` and `CorrelationRobust.of_controlWithin`: finite-control admissibility
  predicate on `CorrelationRobust.encInput` and asymptotic recovery of `CorrelationRobust hash`
  from concrete `WithinCRControl` bounds along every polynomially bounded `ControlProfile`.
-/

public section

namespace Cslib.Crypto.CorrelationRobust

open Cslib Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Universal finite counting lower bound (`1 - |K| / |L| ^ m`) -/

/-- Universal brute-force correlation-robustness adversary: given `(t, u)`, searches `K` for a
key `s` matching `u = fun j => H j (t j + s)`. -/
@[expose]
noncomputable def bruteForceAdversary {m : ℕ} {K L : Type} [Fintype K] [Add K]
    [DecidableEq L] (H : Fin m → K → L) : Adversary m K L :=
  fun p => pure (decide (∃ s : K, (fun j => H j (p.1 j + s)) = p.2))

/-- In `realGame H`, `bruteForceAdversary H` always finds the planted key. -/
theorem realGame_bruteForceAdversary {m : ℕ} {K L : Type} [Fintype K] [Nonempty K]
    [Add K] [DecidableEq L] (H : Fin m → K → L) :
    realGame H (bruteForceAdversary H) = PMF.pure true := by
  simp only [realGame, bruteForceAdversary, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  drop_uniform with s
  drop_uniform with t
  rw [decide_eq_true ⟨s, rfl⟩]

/-- In `idealGame`, for each fixed `t`, at most `|K|` outputs of `H (t + ·)` lie in `Fin m → L`,
so `bruteForceAdversary H` accepts with probability at most `|K| / |L| ^ m`. -/
theorem idealGame_bruteForceAdversary_true_le {m : ℕ} {K L : Type} [Fintype K]
    [Nonempty K] [Add K] [Fintype L] [Nonempty L] [DecidableEq L] (H : Fin m → K → L) :
    idealGame (bruteForceAdversary H) true ≤
      (Fintype.card K : ℝ≥0∞) / (Fintype.card L : ℝ≥0∞) ^ m := by
  classical
  simp only [idealGame, bruteForceAdversary, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbComp.eval_pure]
  refine PMF.bind_apply_le_on_support _ fun t _ => ?_
  rw [PMF.bind_pure_decide_apply_true]
  refine (PMF.toOuterMeasure_uniformOfFintype_le_div (A := Fintype.card K)
    (B := Fintype.card L ^ m) (pow_pos Fintype.card_pos _) ?_).trans_eq (by simp)
  rw [Fintype.card_fun, Fintype.card_fin, mul_comm]
  refine Nat.mul_le_mul_right _ ((Finset.card_le_card
    (t := Finset.univ.image fun s : K => fun j => H j (t j + s)) fun u hu => ?_).trans
    (Finset.card_image_le.trans_eq (Finset.card_univ (α := K))))
  obtain ⟨s, hs⟩ := (Finset.mem_filter.mp hu).2
  exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩

/-- **Universal information-theoretic correlation-robustness lower bound**: every hash `H` has
advantage at least `1 - |K| / |L| ^ m` against `bruteForceAdversary H`. -/
theorem sub_le_advantage_bruteForceAdversary {m : ℕ} {K L : Type} [Fintype K] [Nonempty K]
    [Add K] [Fintype L] [Nonempty L] [DecidableEq L] (H : Fin m → K → L) :
    1 - (Fintype.card K : ℝ≥0) / (Fintype.card L : ℝ≥0) ^ m ≤
      advantage H (bruteForceAdversary H) :=
  Game.tsub_le_advantage_of_le (by simp [realGame_bruteForceAdversary H, Game.succProbability]) <|
    Game.succProbability_le_iff_apply_true_le.mpr <| by
      simpa only [ENNReal.coe_div (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
        ENNReal.coe_natCast, ENNReal.coe_pow] using idealGame_bruteForceAdversary_true_le H

/-! ### PPT realization at exponential batch size (`m k = 2 ^ k`) -/

/-- List-enumeration formulation of `bruteForceAdversary` over `BitString.enumList k`, realized in
polynomial time at `m k = 2 ^ k` by `isPPT_bruteForceDistinguisher_twoPow`. -/
@[expose]
noncomputable def bruteForceDistinguisher (hash : List Bool → Bool) (m : ℕ → ℕ) :
    Distinguisher m := fun k p =>
  pure ((BitString.enumList k).any fun s =>
    List.ofFn p.2 ==
      (List.ofFn fun j => List.ofFn (p.1 j)).map fun tj => hash (List.zipWith xor tj s))

/-- `bruteForceDistinguisher hash m k` computes `bruteForceAdversary (atLevel hash k (m k))`. -/
theorem bruteForceDistinguisher_eq_bruteForceAdversary (hash : List Bool → Bool)
    (m : ℕ → ℕ) (k : ℕ) :
    bruteForceDistinguisher hash m k = bruteForceAdversary (atLevel hash k (m k)) := by
  funext ⟨t, u⟩
  simp only [bruteForceDistinguisher, bruteForceAdversary]
  refine congrArg pure (Bool.eq_iff_iff.mpr ?_)
  simp only [List.any_eq_true, BitString.mem_enumList, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, hEq⟩
    refine ⟨BitString.ofList k s, funext fun j => ?_⟩
    have hmap := congrArg (fun l => l.getD j false) hEq
    have hj : (j : ℕ) < (List.ofFn u).length := by simp
    have hsEq : List.ofFn (BitString.ofList k s) = s := by
      refine List.ext_getElem (by simp [hs]) fun i h₁ h₂ => ?_
      simp [BitString.ofList, h₂]
    have hgetL : (List.ofFn u).getD j false = u j := by simp
    have hgetR : ((List.ofFn fun i => List.ofFn (t i)).map fun tj =>
        hash (List.zipWith xor tj s)).getD j false =
        atLevel hash k (m k) j (t j + BitString.ofList k s) := by
      simp [List.getD_eq_getElem?_getD, atLevel, BitString.ofFn_add, hsEq]
    rw [hgetL, hgetR] at hmap
    exact hmap.symm
  · rintro ⟨s, hs⟩
    refine ⟨List.ofFn s, by simp, ?_⟩
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    have hi : i < m k := by simpa using h₁
    simp only [List.getElem_ofFn, List.getElem_map, ← hs]
    rw [← BitString.ofFn_add]
    rfl

private theorem encInput_inputsList_polyTime (m : ℕ → ℕ) :
    ComputableInPolyTime (fun x : Input m => List.ofFn fun j => List.ofFn (x.inputs j))
      (encInput m) (encList encBits) :=
  (encInput_inputs_polyTime m .id').of_enc_eq fun _ => rfl

private theorem encInput_outputsBits_polyTime (m : ℕ → ℕ) :
    ComputableInPolyTime (fun x : Input m => List.ofFn x.outputs) (encInput m) encBits :=
  (encInput_outputs_polyTime m .id').of_enc_eq fun _ => rfl

/-- At exponential batch size `m k = 2 ^ k`, `bruteForceDistinguisher hash (fun k => 2 ^ k)` runs
in polynomial time in its input length `(encInput (fun k => 2 ^ k) x).length` whenever `hash` is
computable in polynomial time. -/
theorem isPPT_bruteForceDistinguisher_twoPow {hash : List Bool → Bool}
    (hhash : ComputableInPolyTime hash encBits encBool) :
    (bruteForceDistinguisher hash (fun k => 2 ^ k)).IsPPT := by
  let m : ℕ → ℕ := fun k => 2 ^ k
  have hlevel : ComputableInPolyTime (fun x : Input m => x.level) (encInput m) encUnary :=
    encInput_level_polyTime m .id'
  have hinputs := encInput_inputsList_polyTime m
  have hout := encInput_outputsBits_polyTime m
  have hbudget : PolyBounded (fun x : Input m => (encInput m x).length) (fun x => 2 ^ x.level) := by
    refine ⟨id, .id, fun x => ?_⟩
    have hle : ((encBitString (m x.level)) x.outputs).length ≤ (encInput m x).length := by
      simp [encInput, encInputFields, encBits_apply]
      omega
    simpa [m, encBitString] using hle
  have henum : ComputableInPolyTime (fun x : Input m => BitString.enumList x.level)
      (encInput m) (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded hlevel hbudget
  unfold Distinguisher.IsPPT bruteForceDistinguisher
  realize_ppt

/-- **Impossibility of exponential-batch correlation robustness (`m k = 2 ^ k`)**: every
polynomial-time hash is broken by a polynomial-in-input-length `IsPPT` distinguisher at
`m k = 2 ^ k` with advantage at least `1 - 2 ^ k / 2 ^ (2 ^ k)`. -/
theorem exists_ppt_distinguisher_twoPow_ge {hash : List Bool → Bool}
    (hhash : ComputableInPolyTime hash encBits encBool) :
    ∃ D : Distinguisher (fun k => 2 ^ k), D.IsPPT ∧
      ∀ k : ℕ, 1 - (2 : ℝ≥0) ^ k / (2 : ℝ≥0) ^ (2 ^ k) ≤
        advantage (atLevel hash k (2 ^ k)) (D k) := by
  refine ⟨bruteForceDistinguisher hash (fun k => 2 ^ k),
    isPPT_bruteForceDistinguisher_twoPow hhash, fun k => ?_⟩
  rw [bruteForceDistinguisher_eq_bruteForceAdversary]
  simpa [BitString.card] using sub_le_advantage_bruteForceAdversary (atLevel hash k (2 ^ k))

/-! ### Polynomial-time attack against shift-coherent hashes -/

private theorem realGame_eq_pure_true_of_all {hash : List Bool → Bool} {m : ℕ → ℕ} {k : ℕ}
    (D : Distinguisher m)
    (hD : ∀ s (t : Fin (m k) → BitString k),
      ProbComp.eval (D k (t, fun j => atLevel hash k (m k) j (t j + s))) = PMF.pure true) :
    realGame (atLevel hash k (m k)) (D k) = PMF.pure true := by
  simp only [realGame, ProbComp.eval_bind, ProbComp.eval_uniform, hD, PMF.bind_const]

/-- Distinguisher checking whether `u` equals either `(hash (t j))_j` or its bitwise complement. -/
@[expose]
noncomputable def shiftCoherentDistinguisher (hash : List Bool → Bool) (m : ℕ → ℕ) :
    Distinguisher m := fun k p =>
  let expected := List.ofFn fun j => atLevel hash k (m k) j (p.1 j)
  pure ((List.ofFn p.2 == expected) || (List.ofFn p.2 == expected.map Bool.not))

/-- `shiftCoherentDistinguisher hash m` runs in polynomial time in its input length whenever `hash`
is computable in polynomial time. -/
theorem isPPT_shiftCoherentDistinguisher {hash : List Bool → Bool}
    (hhash : ComputableInPolyTime hash encBits encBool) (m : ℕ → ℕ) :
    (shiftCoherentDistinguisher hash m).IsPPT := by
  have hinputs := encInput_inputsList_polyTime m
  have hout := encInput_outputsBits_polyTime m
  unfold Distinguisher.IsPPT shiftCoherentDistinguisher
  have hmapEq (x : Input m) :
      (List.ofFn fun j => atLevel hash x.level (m x.level) j (x.inputs j)) =
        (List.ofFn fun j => List.ofFn (x.inputs j)).map hash := by
    simp [atLevel, Function.comp_def]
  simp_rw [hmapEq]
  realize_ppt

/-- In `idealGame`, for each fixed `t`, `shiftCoherentDistinguisher` accepts at most `2` output
vectors (the unshifted vector and its bitwise complement), so acceptance probability is at most
`2 / 2 ^ (m k)`. -/
theorem idealGame_shiftCoherentDistinguisher_le (hash : List Bool → Bool) (m : ℕ → ℕ)
    (k : ℕ) :
    idealGame (shiftCoherentDistinguisher hash m k) true ≤ (2 : ℝ≥0∞) / 2 ^ (m k) := by
  classical
  simp only [idealGame, shiftCoherentDistinguisher, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbComp.eval_pure]
  refine PMF.bind_apply_le_on_support _ fun t _ => ?_
  let u₀ : BitString (m k) := fun j => atLevel hash k (m k) j (t j)
  let u₁ : BitString (m k) := fun j => !(atLevel hash k (m k) j (t j))
  have h := PMF.bind_pure_decide_apply_true (PMF.uniformOfFintype (BitString (m k)))
    fun u => ((List.ofFn u == List.ofFn u₀) || (List.ofFn u == (List.ofFn u₀).map Bool.not)) =
      true
  simp only [Bool.decide_eq_true] at h
  rw [h]
  refine (PMF.toOuterMeasure_uniformOfFintype_le_div (A := 2) (B := 2 ^ m k) (by positivity)
    ?_).trans_eq (by simp)
  rw [BitString.card, mul_comm 2]
  refine Nat.mul_le_mul_left _ ((Finset.card_le_card (t := {u₀, u₁}) fun u hu => ?_).trans
    Finset.card_le_two)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true, beq_iff_eq,
    List.map_ofFn] at hu
  rcases hu with h0 | h1
  · exact Finset.mem_insert.mpr (Or.inl (List.ofFn_injective h0))
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (List.ofFn_injective h1))

/-- **Affine / shift-coherent hashes fail correlation robustness in PPT**: whenever shifting a
level-`k` input by `s` flips or preserves `hash` uniformly across all `t`,
`shiftCoherentDistinguisher` achieves advantage at least `1 - 2 / 2 ^ (m k)` at level `k`
(`m k = 2` gives advantage `1 / 2`). -/
theorem sub_le_advantage_shiftCoherentDistinguisher {hash : List Bool → Bool} (m : ℕ → ℕ)
    (k : ℕ) (hshift : ∀ s : BitString k, ∃ b : Bool,
      ∀ t : BitString k, hash (List.ofFn (t + s)) = xor (hash (List.ofFn t)) b) :
    1 - (2 : ℝ≥0) / (2 : ℝ≥0) ^ (m k) ≤
      advantage (atLevel hash k (m k)) (shiftCoherentDistinguisher hash m k) := by
  have hreal :
      realGame (atLevel hash k (m k)) (shiftCoherentDistinguisher hash m k) = PMF.pure true := by
    refine realGame_eq_pure_true_of_all (shiftCoherentDistinguisher hash m) fun s t => ?_
    obtain ⟨b, hb⟩ := hshift s
    simp only [shiftCoherentDistinguisher, ProbComp.eval_pure]
    cases b
    · have hl : (List.ofFn fun j => atLevel hash k (m k) j (t j + s)) =
          List.ofFn fun j => atLevel hash k (m k) j (t j) :=
        List.ext_getElem (by simp) fun i h₁ _ => by simp [atLevel, hb]
      simp [hl]
    · have hr : (List.ofFn fun j => atLevel hash k (m k) j (t j + s)) =
          (List.ofFn fun j => atLevel hash k (m k) j (t j)).map Bool.not :=
        List.ext_getElem (by simp) fun i h₁ _ => by simp [atLevel, hb]
      simp [hr]
  exact Game.tsub_le_advantage_of_le (by simp [hreal, Game.succProbability]) <|
    Game.succProbability_le_iff_apply_true_le.mpr <| by
      simpa [ENNReal.coe_div (pow_ne_zero _ two_ne_zero)] using
        idealGame_shiftCoherentDistinguisher_le hash m k

/-- Any hash whose outputs transform coherently under additive input shifts at infinitely many
levels fails `CorrelationRobust`: at batch size `2` the advantage of `shiftCoherentDistinguisher`
is at least `1 / 2` at each such level. -/
theorem not_correlationRobust_of_shiftCoherent {hash : List Bool → Bool}
    (hshift : ∃ᶠ k in Filter.atTop, ∀ s : BitString k, ∃ b : Bool,
      ∀ t : BitString k, hash (List.ofFn (t + s)) = xor (hash (List.ofFn t)) b) :
    ¬ CorrelationRobust hash := by
  intro hcr
  refine not_negligible_of_frequently_ge (c := 1 / 2) (by norm_num) ?_
    (hcr.secure (fun _ => 2) (PolynomiallyBounded.const 2) (shiftCoherentDistinguisher hash _)
      (isPPT_shiftCoherentDistinguisher hcr.polyTime _))
  refine hshift.mono fun k hk => ?_
  have hhalfEq : (1 - (2 : ℝ≥0) / (2 : ℝ≥0) ^ 2) = (1 / 2 : ℝ≥0) := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (by norm_num)]
    norm_num
  simpa only [hhalfEq] using sub_le_advantage_shiftCoherentDistinguisher (fun _ => 2) k hk

/-- The first-bit word hash `fun xs => xs.headD false` is not correlation robust: at every level
`k`, shifting `t` by `s` uniformly preserves or flips the first bit across all `t`. -/
theorem not_correlationRobust_headD : ¬ CorrelationRobust fun xs : List Bool => xs.headD false :=
  not_correlationRobust_of_shiftCoherent <| Filter.Frequently.of_forall fun k s => by
    cases k with
    | zero => exact ⟨false, fun t => by simp [List.ofFn_zero]⟩
    | succ k' =>
      refine ⟨s 0, fun t => ?_⟩
      simp only [List.ofFn_succ, List.headD_cons, Pi.add_apply, Bool.add_eq_xor]

/-- Finite-control admissibility for correlation-robustness distinguishers
(`CorrelationRobust.encInput`) with bounded work tapes, control states, and step schedule. -/
abbrev WithinCRControl (m : ℕ → ℕ) (k : ℕ) (B : ControlProfile) (D : Distinguisher m) : Prop :=
  WithinControlProfile (encInput m) encBool k B fun x => D x.level (x.inputs, x.outputs)

/-- Asymptotic recovery of `CorrelationRobust hash` from polynomial-time computability of `hash`
and concrete `WithinCRControl` indistinguishability along every polynomially bounded
`ControlProfile`. -/
theorem of_controlWithin {hash : List Bool → Bool}
    (hh : ComputableInPolyTime hash encBits encBool)
    (hsec : ∀ m : ℕ → ℕ, PolynomiallyBounded m →
      ∃ εCR : ℕ → ControlProfile → ℝ≥0,
        Game.IndistinguishableWithin
          (fun (D : Distinguisher m) k => realGame (atLevel hash k (m k)) (D k))
          (fun D k => idealGame (D k)) (WithinCRControl m) εCR ∧
        ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun k => εCR k B) :
    CorrelationRobust hash := by
  refine ⟨hh, fun m hm => ?_⟩
  obtain ⟨εCR, hind, hneg⟩ := hsec m hm
  exact hind.indistinguishable
    (fun r : ℕ → ControlProfile =>
      ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧ r = fun _ => B)
    (fun D hD => by
      obtain ⟨B, hBpoly, hBD⟩ := exists_withinControlProfile_of_isPPTOn hD
      exact ⟨fun _ => B, ⟨B, hBpoly, rfl⟩, Filter.Eventually.of_forall hBD⟩)
    (by rintro _ ⟨B, hB, rfl⟩; exact hneg B hB)

end Cslib.Crypto.CorrelationRobust
