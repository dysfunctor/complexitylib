/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LazyDiagonal
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LinearNondeterministicTime.TranscriptComplexity
import CslibFrontier.Computability.Complexity.Classes.Time.BoundedExists
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.NatPolynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fourth-root scaling and transcript-based linear lazy diagonalization

Constructs the explicit nondeterministic diagonal language `linLazyLanguage g K_desc c_H` for any
monotone, unbounded function `g : ℕ → ℕ` computable from binary to unary in polynomial time, and
proves both halves of the sharp linear-time nondeterministic hierarchy:

1. **Lower bound (`linLazyLanguage_notMem_NTIME_id`):** along any interval `[P, 2 ^ H P - 1]`
   encoding a linear-time verifier, below-horizon steps propagate acceptance from `x (m + 1)` to
   `x m` via `validTranscript`, while the horizon step negates exhaustive search at `x P`.
2. **Upper bound (`exists_linLazyLanguage_mem_NTIME`):** with fourth-root scaling
   `scaleF g m = ⌊(g (m - 1)) ^ (1/4)⌋ + 1` and short-description guard `(|code| + 1) ^ K_desc ≤
   scaleF g |w|`, total verification time on length `n` is `O(n · scaleF g (n + 1) ^ 4) =
   O(n · g n)`.

## Main definitions

* `Cslib.Complexity.LinearNTIME.linLazyLanguage`: the transcript-based linear lazy diagonal
  language.

## Main results

* `Cslib.Complexity.LinearNTIME.linLazyLanguage_notMem_NTIME_id`:
  `linLazyLanguage g K_desc c_H ∉ NTIME encBits id`.
* `Cslib.Complexity.LinearNTIME.exists_linLazyLanguage_mem_NTIME`:
  there exist constants `K_desc, c_H` such that
  `linLazyLanguage g K_desc c_H ∈ NTIME encBits (fun n => n * g n)`.

## Implementation notes

Evaluating `scaleF g` at `m = n + 1` looks up `g ((n + 1) - 1) = g n`, yielding
`(scaleF g (n + 1)) ^ 4 ≤ 16 * (g n + 1)` with no smoothness hypothesis on `g`. The horizon
comparison `Nat.size (|x| + shift) ≤ 2 ^ (P + c_H)` is computed in `O(|x|)` time via iterated
`Nat.size` (`horizonTest_inO`) without materializing `2 ^ (P + c_H)`.
-/

public section

namespace Cslib.Complexity.LinearNTIME

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal
open _root_.Turing.MultiTapeTM.Encodings Filter

/-! ### Fourth-root scaling `scaleF` -/

/-- Fourth-root scaling `f g m = ⌊(g (m - 1)) ^ (1/4)⌋ + 1`. Evaluating at `m = n + 1` depends only
on `g n`, so `(f g (n + 1)) ^ 4 ≤ 16 * (g n + 1)` with zero smoothness assumption on `g`. -/
private def scaleF (g : ℕ → ℕ) (m : ℕ) : ℕ :=
  ((List.range (g (m - 1) + 1)).filter fun r => decide (r ^ 4 ≤ g (m - 1))).length

private lemma pow_four_eq_sq_mul_sq (r : ℕ) : r ^ 4 = (r * r) * (r * r) := by ring

section Scaling

variable {g : ℕ → ℕ}

private lemma scaleF_eq_sqrt_sqrt (g : ℕ → ℕ) (m : ℕ) :
    scaleF g m = Nat.sqrt (Nat.sqrt (g (m - 1))) + 1 := by
  unfold scaleF
  set a := g (m - 1)
  set k := Nat.sqrt (Nat.sqrt a)
  have hk_le : k ≤ a := (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self a)
  have hiff (r : ℕ) : r ^ 4 ≤ a ↔ r ≤ k := by
    rw [pow_four_eq_sq_mul_sq, ← Nat.le_sqrt, ← Nat.le_sqrt]
  have hfilt : (List.range (a + 1)).filter (fun r => decide (r ^ 4 ≤ a)) = List.range (k + 1) := by
    have hsplit : List.range (a + 1) = List.range (k + 1) ++
        (List.range (a - k)).map (fun i => k + 1 + i) := by
      refine List.ext_getElem ?_ fun i h₁ h₂ => ?_
      · simp
        omega
      · simp only [List.getElem_range]
        by_cases hi : i < k + 1
        · rw [List.getElem_append_left (by simp [hi])]
          simp
        · have hge : (List.range (k + 1)).length ≤ i := by
            simp
            omega
          rw [List.getElem_append_right hge]
          simp only [List.getElem_map, List.getElem_range, List.length_range]
          omega
    rw [hsplit, List.filter_append]
    have hleft :
        (List.range (k + 1)).filter (fun r => decide (r ^ 4 ≤ a)) = List.range (k + 1) := by
      rw [List.filter_eq_self]
      intro r hr
      rw [List.mem_range] at hr
      rw [decide_eq_true_eq, hiff]
      omega
    have hright : ((List.range (a - k)).map (fun i => k + 1 + i)).filter
        (fun r => decide (r ^ 4 ≤ a)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
      rw [decide_eq_true_eq, hiff]
      omega
    rw [hleft, hright, List.append_nil]
  simp only [hfilt, List.length_range]

private lemma one_le_scaleF (g : ℕ → ℕ) (m : ℕ) : 1 ≤ scaleF g m := by
  rw [scaleF_eq_sqrt_sqrt]
  exact Nat.succ_pos _

private lemma scaleF_mono (hmono : Monotone g) : Monotone (scaleF g) := by
  intro a b hab
  rw [scaleF_eq_sqrt_sqrt, scaleF_eq_sqrt_sqrt]
  exact Nat.succ_le_succ (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (hmono (Nat.sub_le_sub_right hab 1))))

private lemma scaleF_pow_four_le (g : ℕ → ℕ) (n : ℕ) :
    (scaleF g (n + 1)) ^ 4 ≤ 16 * (g n + 1) := by
  rw [scaleF_eq_sqrt_sqrt, Nat.add_sub_cancel]
  set k := Nat.sqrt (Nat.sqrt (g n))
  have hk4 : k ^ 4 ≤ g n := by
    have h1 : k * k ≤ Nat.sqrt (g n) := Nat.sqrt_le (Nat.sqrt (g n))
    have h2 : Nat.sqrt (g n) * Nat.sqrt (g n) ≤ g n := Nat.sqrt_le (g n)
    calc k ^ 4 = (k * k) * (k * k) := pow_four_eq_sq_mul_sq k
      _ ≤ Nat.sqrt (g n) * Nat.sqrt (g n) := Nat.mul_le_mul h1 h1
      _ ≤ g n := h2
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0]
    omega
  · have hle : k + 1 ≤ 2 * k := by omega
    calc (k + 1) ^ 4 ≤ (2 * k) ^ 4 := Nat.pow_le_pow_left hle 4
      _ = 16 * k ^ 4 := by ring
      _ ≤ 16 * (g n + 1) := by omega

private lemma tendsto_scaleF_atTop (htend : Tendsto g atTop atTop) :
    Tendsto (scaleF g) atTop atTop := by
  rw [tendsto_atTop_atTop] at htend ⊢
  intro b
  obtain ⟨N, hN⟩ := htend (b ^ 4)
  refine ⟨N + 1, fun m hm => ?_⟩
  rw [scaleF_eq_sqrt_sqrt]
  have h1 : b ^ 4 ≤ g (m - 1) := hN (m - 1) (by omega)
  have h2 : b * b ≤ Nat.sqrt (g (m - 1)) :=
    Nat.le_sqrt.mpr (by simpa only [pow_four_eq_sq_mul_sq] using h1)
  have h3 : b ≤ Nat.sqrt (Nat.sqrt (g (m - 1))) := Nat.le_sqrt.mpr h2
  omega

private lemma computableInPolyTime_scaleF (hg : ComputableInPolyTime g encNat encUnary) :
    ComputableInPolyTime (scaleF g) encNat encUnary := by
  have hgm : ComputableInPolyTime (fun m : ℕ => g (m - 1)) encNat encUnary :=
    hg.comp (by polytime)
  have hrng : ComputableInPolyTime (fun m : ℕ => List.range (g (m - 1) + 1))
      encNat (encList encUnary) := by
    polytime
  have hr4 : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 ^ 4 ≤ g (p.1 - 1)))
      (encProd encNat encUnary) encBool := by
    have hle : ComputableInPolyTime
        (fun p : ℕ × ℕ => decide ((p.2 * p.2) * (p.2 * p.2) ≤ g (p.1 - 1)))
        (encProd encNat encUnary) encBool := by
      have hgm1 : ComputableInPolyTime (fun p : ℕ × ℕ => g (p.1 - 1))
          (encProd encNat encUnary) encUnary :=
        hgm.comp (by polytime)
      polytime
    refine hle.of_enc_eq fun p => ?_
    congr 1
    simp [pow_four_eq_sq_mul_sq]
  exact (ComputableInPolyTime.length encUnary).comp
    (ComputableInPolyTime.filterWithInput hrng hr4)

end Scaling

/-! ### Linear lazy-diagonal verifier and language -/

/-- Certificate length `L g m = m * scaleF g m` for the simulated linear-time verifier. -/
private def linCertLen (g : ℕ → ℕ) (m : ℕ) : ℕ := m * scaleF g m

/-- Step budget `β g m = (m + 1) * (scaleF g m) ^ 2` for the simulated linear-time verifier. -/
private def linBudget (g : ℕ → ℕ) (m : ℕ) : ℕ := (m + 1) * (scaleF g m) ^ 2

/-- Total witness length `W g m = 16 * (m + 1) * (scaleF g m) ^ 3` for the linear lazy diagonal. -/
private def linWitLen (g : ℕ → ℕ) (m : ℕ) : ℕ := 16 * (m + 1) * (scaleF g m) ^ 3

/-- Short-description predicate `(|code| + 1) ^ K_desc ≤ scaleF g |w|`. -/
private def shortDescG (g : ℕ → ℕ) (K_desc : ℕ) (w : List Bool) : Bool :=
  decide (((undelimit w).length + 1) ^ K_desc ≤ scaleF g w.length)

/-- Horizon `2 ^ (P + c_H)` of the interval starting at `P = 2 * |w| + 1`. -/
private def linHorizon (c_H P : ℕ) : ℕ := 2 ^ (P + c_H)

/-- Transcript-based lazy-diagonal verifier on `(x, w)`. -/
private def linLazyVerifier (g : ℕ → ℕ) (K_desc c_H : ℕ) (p : List Bool × List Bool) : Bool :=
  let w_desc := undelimit p.1
  let code := undelimit w_desc
  let P := 2 * w_desc.length + 1
  if !shortDescG g K_desc w_desc then false
  else if Nat.size (p.1.length + 1) ≤ linHorizon c_H P then
    let v := undelimit p.2
    let rawτ := undelimit (dropDelimited p.2)
    decide (v.length = linCertLen g (p.1.length + 1)) &&
      validTranscript (decodeDesc code) (delimit (p.1 ++ [false]) ++ v)
        (linBudget g (p.1.length + 1)) rawτ
  else if Nat.size p.1.length ≤ linHorizon c_H P then
    !(Cslib.BitString.enumList (linCertLen g P)).any fun v =>
      !Diagonal.verdict (universal (decodeDesc code, (delimit (delimit w_desc) ++ v).map eBit,
        linBudget g P))
  else false

/-- The explicit linear-time lazy diagonal language. -/
def linLazyLanguage (g : ℕ → ℕ) (K_desc c_H : ℕ) : Set (List Bool) :=
  {x | ∃ w : List Bool, w.length = linWitLen g (x.length + 1) ∧
    linLazyVerifier g K_desc c_H (x, w) = true}

/-! ### Lower bound: `linLazyLanguage g K_desc c_H ∉ NTIME encBits id` -/

private lemma linBudget_ge_of_scaleF_big {g : ℕ → ℕ} {c₂ : ℕ} {y v : List Bool}
    (hbig : 2 * c₂ + 2 ≤ scaleF g y.length) (hv : v.length = linCertLen g y.length) :
    c₂ * ((encProd encBits encBits (y, v)).length + 1) ≤ linBudget g y.length := by
  have hlen : (encProd encBits encBits (y, v)).length + 1 =
      2 * y.length + 2 + y.length * scaleF g y.length := by
    enc_len [hv, linCertLen]
  rw [hlen, linBudget]
  have h2 : 2 * y.length + 2 + y.length * scaleF g y.length ≤
      (y.length + 1) * (scaleF g y.length + 2) := by
    have : (y.length + 1) * (scaleF g y.length + 2) =
        y.length * scaleF g y.length + 2 * y.length + scaleF g y.length + 2 := by ring
    omega
  have h3 : c₂ * (scaleF g y.length + 2) ≤ (scaleF g y.length) ^ 2 := by
    calc c₂ * (scaleF g y.length + 2) ≤ c₂ * (2 * scaleF g y.length) :=
          Nat.mul_le_mul_left c₂ (by omega)
      _ = (2 * c₂) * scaleF g y.length := by ring
      _ ≤ scaleF g y.length * scaleF g y.length := Nat.mul_le_mul_right _ (by omega)
      _ = (scaleF g y.length) ^ 2 := (sq _).symm
  calc c₂ * (2 * y.length + 2 + y.length * scaleF g y.length)
      ≤ c₂ * ((y.length + 1) * (scaleF g y.length + 2)) := Nat.mul_le_mul_left c₂ h2
    _ = (y.length + 1) * (c₂ * (scaleF g y.length + 2)) := by ring
    _ ≤ (y.length + 1) * (scaleF g y.length) ^ 2 := Nat.mul_le_mul_left _ h3

private lemma linLazy_step_iff {g : ℕ → ℕ} {K_desc c_H k P m : ℕ}
    {State : Type} [Fintype State] (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State)
    {V : List Bool × List Bool → Bool}
    {w_desc : List Bool} {x : ℕ → List Bool}
    (hx_eq : ∀ r, x r = delimit w_desc ++ List.replicate (r - P) false)
    (hP : P = 2 * w_desc.length + 1) (hm : P ≤ m)
    (hf_big : 2 * (desc eS eBit tm).table.length.size + 1 ≤ scaleF g (m + 1))
    (hverif : ∀ w, linLazyVerifier g K_desc c_H (x m, w) =
      (decide ((undelimit w).length = linCertLen g (m + 1)) &&
        validTranscript (desc eS eBit tm) (delimit (x m ++ [false]) ++ undelimit w)
          (linBudget g (m + 1)) (undelimit (dropDelimited w))))
    (hsim_exact : ∀ v, v.length = linCertLen g (m + 1) →
      (!Diagonal.verdict (universal (desc eS eBit tm,
        (delimit (x (m + 1)) ++ v).map eBit, linBudget g (m + 1)))) = V (x (m + 1), v))
    (hsim_true : ∀ v, v.length = linCertLen g (m + 1) → V (x (m + 1), v) = true →
      simulate (desc eS eBit tm) ((delimit (x (m + 1)) ++ v).map eBit) (linBudget g (m + 1)) =
        ([eBit true], true))
    (hiff_next : x (m + 1) ∈ linLazyLanguage g K_desc c_H ↔
      ∃ v : List Bool, v.length = linCertLen g (m + 1) ∧ V (x (m + 1), v) = true) :
    x m ∈ linLazyLanguage g K_desc c_H ↔ x (m + 1) ∈ linLazyLanguage g K_desc c_H := by
  have hxlen (r : ℕ) (hr : P ≤ r) : (x r).length = r := by
    enc_len [hx_eq]
  have hnext : x m ++ [false] = x (m + 1) := by
    have hsub : m - P + 1 = m + 1 - P := by omega
    simp only [hx_eq, List.append_assoc, ← List.replicate_succ', hsub]
  rw [hiff_next, linLazyLanguage, Set.mem_ofPred_eq, hxlen m hm]
  constructor
  · -- Soundness direction: extract certificate `v = undelimit w` from an accepting transcript.
    rintro ⟨w, -, hwv⟩
    rw [hverif w, hnext, Bool.and_eq_true, decide_eq_true_eq] at hwv
    obtain ⟨hv_len, htr⟩ := hwv
    refine ⟨undelimit w, hv_len, ?_⟩
    rw [← hsim_exact (undelimit w) hv_len]
    have huniv : universal (desc eS eBit tm,
        (delimit (x (m + 1)) ++ undelimit w).map eBit, linBudget g (m + 1)) =
        ([eBit true], true) := by
      simpa only [universal] using simulate_eq_accept_of_validTranscript htr
    rw [huniv]
    rfl
  · -- Completeness direction: build a transcript `τ` and pack `(v, encList encNat τ)` into `w`.
    rintro ⟨v, hv_len, hVv⟩
    obtain ⟨τ, hτ_le, hτ_lt, hvalid⟩ :=
      exists_validTranscript_of_simulate eS tm (raw := delimit (x (m + 1)) ++ v)
        (T := linBudget g (m + 1)) (hsim_true v hv_len hVv)
    set rawτ := encList encNat τ
    have hrawτ_len :
        rawτ.length ≤ linBudget g (m + 1) * (2 * (desc eS eBit tm).table.length.size + 1) := by
      have h1 := length_encList_le encNat τ (b := (desc eS eBit tm).table.length.size)
        fun idx hidx => by
          rw [encNat_apply, Nat.size_eq_bits_len]
          exact Nat.size_le_size (hτ_lt idx hidx).le
      exact h1.trans (Nat.mul_le_mul_right _ hτ_le)
    have hpack_le : (delimit v ++ delimit rawτ).length ≤ linWitLen g (m + 1) := by
      have hrawτ_le2 : rawτ.length ≤ (m + 2) * (scaleF g (m + 1)) ^ 3 :=
        (hrawτ_len.trans (Nat.mul_le_mul_left _ hf_big)).trans_eq (by
          unfold linBudget
          ring)
      have hv_le2 : v.length ≤ (m + 2) * (scaleF g (m + 1)) ^ 3 := by
        rw [hv_len, linCertLen]
        calc (m + 1) * scaleF g (m + 1)
            ≤ (m + 2) * (scaleF g (m + 1) * (scaleF g (m + 1)) ^ 2) :=
              Nat.mul_le_mul (by omega)
                (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (one_le_scaleF g _)))
          _ = (m + 2) * (scaleF g (m + 1)) ^ 3 := by ring
      simp only [List.length_append, length_delimit]
      have h16 : 1 ≤ (m + 2) * (scaleF g (m + 1)) ^ 3 :=
        Nat.mul_pos (by omega) (Nat.pow_pos (one_le_scaleF g _))
      have hW_eq' : linWitLen g (m + 1) = 16 * ((m + 2) * (scaleF g (m + 1)) ^ 3) := by
        unfold linWitLen
        ring
      omega
    let w := delimit v ++ delimit rawτ ++
      List.replicate (linWitLen g (m + 1) - (delimit v ++ delimit rawτ).length) false
    have hw_len : w.length = linWitLen g (m + 1) := by
      dsimp only [w]
      rw [List.length_append, List.length_replicate]
      omega
    refine ⟨w, hw_len, ?_⟩
    rw [hverif w, hnext, Bool.and_eq_true, decide_eq_true_eq]
    have hunf_w : undelimit w = v := by
      simp only [w, List.append_assoc, undelimit_delimit_append]
    have hdrp_w : undelimit (dropDelimited w) = rawτ := by
      simp only [w, List.append_assoc, dropDelimited_delimit_append, undelimit_delimit_append]
    rw [hunf_w, hdrp_w]
    exact ⟨hv_len, hvalid⟩

private lemma linLazy_horizon_iff {g : ℕ → ℕ} {K_desc c_H P : ℕ} {d : Desc}
    {V : List Bool × List Bool → Bool} {w_desc xU : List Bool}
    (hverif : ∀ w, linLazyVerifier g K_desc c_H (xU, w) =
      !(Cslib.BitString.enumList (linCertLen g P)).any fun v =>
        !Diagonal.verdict
          (universal (d, (delimit (delimit w_desc) ++ v).map eBit, linBudget g P)))
    (hsim_exact : ∀ v, v.length = linCertLen g P →
      (!Diagonal.verdict
        (universal (d, (delimit (delimit w_desc) ++ v).map eBit, linBudget g P))) =
        V (delimit w_desc, v))
    (hiff_P : delimit w_desc ∈ linLazyLanguage g K_desc c_H ↔
      ∃ v : List Bool, v.length = linCertLen g P ∧ V (delimit w_desc, v) = true) :
    xU ∈ linLazyLanguage g K_desc c_H ↔ delimit w_desc ∉ linLazyLanguage g K_desc c_H := by
  rw [hiff_P, linLazyLanguage, Set.mem_ofPred_eq]
  simp only [hverif, Bool.not_eq_true', List.any_eq_false, Cslib.BitString.mem_enumList,
    not_exists, not_and, Bool.not_eq_true]
  have hV_match (v : List Bool) (hv : v.length = linCertLen g P) :
      (¬ Diagonal.verdict
        (universal (d, (delimit (delimit w_desc) ++ v).map eBit, linBudget g P)) = false) ↔
        V (delimit w_desc, v) = false := by
    have h1 := hsim_exact v hv
    cases hV : V (delimit w_desc, v) <;> cases hD : Diagonal.verdict
      (universal (d, (delimit (delimit w_desc) ++ v).map eBit, linBudget g P)) <;> simp_all
  constructor
  · rintro ⟨_, _, hall⟩ v hv
    exact (hV_match v hv).mp (hall v hv)
  · intro hall
    exact ⟨List.replicate _ false, List.length_replicate .., fun v hv =>
      (hV_match v hv).mpr (hall v hv)⟩

/-- Padded description word `delimit (eDesc d) ++ 1 ^ M` used to anchor a diagonal interval. -/
private abbrev descPad (d : Desc) (M : ℕ) : List Bool :=
  delimit (eDesc d) ++ List.replicate M true

/-- Chain word of length `m` anchored at `w_desc` (`delimit w_desc ++ 0 ^ (m - P)`). -/
private abbrev chainWord (w_desc : List Bool) (m : ℕ) : List Bool :=
  delimit w_desc ++ List.replicate (m - (2 * w_desc.length + 1)) false

private lemma linLazyVerifier_on_chain {g : ℕ → ℕ} {K_desc c_H M m : ℕ} {d : Desc}
    (hshort : shortDescG g K_desc (descPad d M) = true)
    (hm : 2 * (descPad d M).length + 1 ≤ m) (w : List Bool) :
    linLazyVerifier g K_desc c_H (chainWord (descPad d M) m, w) =
      if Nat.size (m + 1) ≤ linHorizon c_H (2 * (descPad d M).length + 1) then
        decide ((undelimit w).length = linCertLen g (m + 1)) &&
          validTranscript d (delimit (chainWord (descPad d M) m ++ [false]) ++ undelimit w)
            (linBudget g (m + 1)) (undelimit (dropDelimited w))
      else if Nat.size m ≤ linHorizon c_H (2 * (descPad d M).length + 1) then
        !(Cslib.BitString.enumList (linCertLen g (2 * (descPad d M).length + 1))).any fun v =>
          !Diagonal.verdict
            (universal (d, (delimit (delimit (descPad d M)) ++ v).map eBit,
              linBudget g (2 * (descPad d M).length + 1)))
      else false := by
  have hlen : (chainWord (descPad d M) m).length = m := by
    simp only [chainWord, descPad, List.length_append, length_delimit, List.length_replicate]
      at hm ⊢
    omega
  have hu : undelimit (chainWord (descPad d M) m) = descPad d M := undelimit_delimit_append _ _
  have hc : undelimit (descPad d M) = eDesc d := undelimit_delimit_append _ _
  simp only [linLazyVerifier, hu, hc, hshort, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hlen, decodeDesc_eDesc]

private lemma iff_of_step_chain {P : ℕ → Prop} {a b : ℕ} (hab : a ≤ b)
    (hstep : ∀ m, a ≤ m → m < b → (P m ↔ P (m + 1))) : P a ↔ P b := by
  have h (j : ℕ) (hj : j ≤ b - a) : P (b - j) ↔ P b := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hsub : b - j = b - (j + 1) + 1 := by omega
      rw [← ih (by omega), hsub, ← hstep (b - (j + 1)) (by omega) (by omega)]
  simpa only [Nat.sub_sub_self hab] using h (b - a) le_rfl

/-- Lower bound: whenever `g → ∞`, the linear lazy diagonal language lies outside
`NTIME encBits id`. -/
lemma linLazyLanguage_notMem_NTIME_id {g : ℕ → ℕ}
    (htend : Tendsto g atTop atTop) (K_desc c_H : ℕ) :
    linLazyLanguage g K_desc c_H ∉ NTIME encBits id := by
  intro hD
  -- Phase 1: extract a linear-time deterministic verifier `tm` for `linLazyLanguage` and encode it.
  obtain ⟨V, c, hV, hmem⟩ := exists_verifier_of_mem_NTIME hD
  obtain ⟨c₂, ⟨k, State, hfin, tm, htm⟩, -⟩ := hV
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  set d := desc eS eBit tm with hd_def
  set code := eDesc d with hcode
  obtain ⟨M₁, hM₁⟩ := (tendsto_atTop_atTop.mp (tendsto_scaleF_atTop htend))
    (2 * c + 2 * c₂ + 2 * d.table.length.size + (code.length + 1) ^ K_desc + 16)
  set M := max M₁ 4
  have hf_big (m : ℕ) (hm : M ≤ m) :
      2 * c + 2 * c₂ + 2 * d.table.length.size + (code.length + 1) ^ K_desc + 16 ≤ scaleF g m :=
    hM₁ m ((le_max_left _ _).trans hm)
  have hL_ge (m : ℕ) (hm : M ≤ m) : c * m + c ≤ linCertLen g m := by
    have h1 := hf_big m hm
    calc c * m + c ≤ c * m + c * m := Nat.add_le_add_left (Nat.le_mul_of_pos_right c (by omega)) _
      _ = m * (2 * c) := by ring
      _ ≤ m * scaleF g m := Nat.mul_le_mul_left m (by omega)
  -- Phase 2: show `universal` simulates `V` exactly for all inputs of length `≥ M`.
  have hsim_exact (y v : List Bool) (hy : M ≤ y.length) (hv : v.length = linCertLen g y.length) :
      simulate d ((delimit y ++ v).map eBit) (linBudget g y.length) =
        ([eBit (V (y, v))], true) := by
    have h1 := hf_big y.length hy
    obtain ⟨hhalt, hout⟩ := (htm (y, v)).runFrom_of_le (linBudget_ge_of_scaleF_big (by omega) hv)
    simp only [encProd_apply, encBits_apply, encBool_apply] at hhalt hout
    rw [hd_def, simulate_desc, hout]
    simp only [List.map_cons, List.map_nil, Cfg.Halted] at hhalt ⊢
    rw [hhalt]
    rfl
  have hverd_exact (y v : List Bool) (hy : M ≤ y.length) (hv : v.length = linCertLen g y.length) :
      (!Diagonal.verdict (universal (d, (delimit y ++ v).map eBit, linBudget g y.length))) =
        V (y, v) := by
    have huniv : universal (d, (delimit y ++ v).map eBit, linBudget g y.length) =
        ([eBit (V (y, v))], true) := hsim_exact y v hy hv
    rw [huniv]
    cases V (y, v) <;> simp [Diagonal.verdict, eBit]
  have hiff_V (y : List Bool) (hy : M ≤ y.length) :
      y ∈ linLazyLanguage g K_desc c_H ↔
        ∃ v : List Bool, v.length = linCertLen g y.length ∧ V (y, v) = true :=
    hmem y (linCertLen g y.length) (by simpa only [encBits_apply, id_eq] using hL_ge y.length hy)
  -- Phase 3: run the lazy diagonal chain from `P` to `U = 2 ^ E - 1` and derive a contradiction.
  set w_desc := descPad d M
  set P := 2 * w_desc.length + 1
  set E := linHorizon c_H P
  set x : ℕ → List Bool := chainWord w_desc
  have hwlen : w_desc.length = 2 * code.length + 1 + M := by simp [w_desc, descPad, code]
  have hxlen (m : ℕ) (hm : P ≤ m) : (x m).length = m := by
    enc_len [x, chainWord]
  have hshort : shortDescG g K_desc w_desc = true := by
    rw [shortDescG, decide_eq_true_eq, undelimit_delimit_append, ← hcode]
    have := hf_big w_desc.length (by omega)
    omega
  have hPE : P + 1 < 2 ^ E :=
    lt_of_le_of_lt (lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right P c_H))) Nat.lt_two_pow_self
  set U := 2 ^ E - 1
  have hverifier (m : ℕ) (hm : P ≤ m) (w : List Bool) :=
    linLazyVerifier_on_chain (g := g) (K_desc := K_desc) (c_H := c_H) (d := d) hshort hm w
  have hstep (m : ℕ) (hm : P ≤ m) (hmU : m < U) :
      x m ∈ linLazyLanguage g K_desc c_H ↔ x (m + 1) ∈ linLazyLanguage g K_desc c_H := by
    have hsize : Nat.size (m + 1) ≤ E := Nat.size_le.mpr (by omega)
    have hm1_len : (x (m + 1)).length = m + 1 := hxlen (m + 1) (by omega)
    have hbig_step : 2 * d.table.length.size + 1 ≤ scaleF g (m + 1) := by
      have := hf_big (m + 1) (by omega)
      omega
    refine linLazy_step_iff eS tm (fun _ => rfl) rfl hm hbig_step
      (fun w => by
        dsimp only [E, P, w_desc, code] at hsize
        simpa only [hsize, ↓reduceIte, d, x, w_desc, code, P] using hverifier m hm w)
      (fun v hv => by
        simpa only [hm1_len] using hverd_exact (x (m + 1)) v (by omega) (hm1_len.symm ▸ hv))
      (fun v hv hVv => by
        simpa only [hm1_len, hVv] using hsim_exact (x (m + 1)) v (by omega) (hm1_len.symm ▸ hv))
      (by simpa only [hm1_len] using hiff_V (x (m + 1)) (by omega))
  have hend : x U ∈ linLazyLanguage g K_desc c_H ↔ x P ∉ linLazyLanguage g K_desc c_H := by
    have hU1 : U + 1 = 2 ^ E := by omega
    have hsize₁ : ¬ Nat.size (U + 1) ≤ E := by
      rw [Nat.size_le, hU1]
      exact lt_irrefl _
    have hsize₂ : Nat.size U ≤ E := Nat.size_le.mpr (by omega)
    have hbase : x P = delimit w_desc := by simp [x, chainWord, P]
    have hPlen : (delimit w_desc).length = P := by rw [← hbase, hxlen P le_rfl]
    rw [hbase]
    refine linLazy_horizon_iff
      (fun w => by
        dsimp only [E, P, w_desc, code] at hsize₁ hsize₂
        simpa only [hsize₁, hsize₂, ↓reduceIte, x, w_desc, code, P] using hverifier U (by omega) w)
      (fun v hv => by
        simpa only [hPlen] using hverd_exact (delimit w_desc) v (by omega) (hPlen.symm ▸ hv))
      (by simpa only [hPlen] using hiff_V (delimit w_desc) (by omega))
  exact iff_not_self ((iff_of_step_chain (by omega : P ≤ U) hstep).trans hend)

/-! ### Upper bound: `linLazyLanguage g K_desc c_H ∈ NTIME encBits (fun n => n * g n)` -/

/-- Log-log horizon test in linear time `O(|x|)` without materializing `2 ^ (P + c_H)`. -/
private lemma horizonTest_inO (c_H shift : ℕ) :
    ComputableInOWithOutput (fun x : List Bool =>
        decide (Nat.size (x.length + shift) ≤ linHorizon c_H (2 * (undelimit x).length + 1)))
      encBits encBool (fun x => x.length) (fun x => x.length) := by
  have hlen := ComputableInOWithOutput.lengthNat
  have hulen : ComputableInOWithOutput (fun x : List Bool => (undelimit x).length) encBits encNat
      (fun x => x.length) (fun x => x.length) :=
    (ComputableInOWithOutput.lengthNat.comp_linear
      (ComputableInOWithOutput.of_linear (.of_undelimit fun _ => rfl))).mono 4
      (fun _ => by
        simp only [encBits_apply]
        omega)
      (fun _ => by
        simp only [encBits_apply]
        omega)
  have htest_pt : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (Nat.size (Nat.size (p.1 + shift) - 1) ≤ 2 * p.2 + 1 + c_H))
      (encProd encNat encNat) encBool := by
    have hs1 : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.size (p.1 + shift))
        (encProd encNat encNat) encNat :=
      ComputableInPolyTime.unary_to_binary.comp' (by polytime)
    have hs2 : ComputableInPolyTime (fun p : ℕ × ℕ => Nat.size (Nat.size (p.1 + shift) - 1))
        (encProd encNat encNat) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.binary_size.comp (ComputableInPolyTime.binary_sub' hs1 (.const 1)))
    exact ComputableInPolyTime.binary_le' hs2 (by fun_prop)
  have hres := (htest_pt.natPair_inO.comp (hlen.prod hulen)).of_enc_eq (encC := encBool)
    (g := fun x : List Bool =>
      decide (Nat.size (x.length + shift) ≤ linHorizon c_H (2 * (undelimit x).length + 1)))
      fun x => by
    simp only [Function.comp_apply, encBool_apply, List.cons.injEq, and_true, linHorizon]
    refine decide_eq_decide.mpr ?_
    conv_rhs => rw [Nat.size_le]
    have := Nat.two_pow_pos (2 * (undelimit x).length + 1 + c_H)
    omega
  refine hres.mono 8 (fun x => ?_) (fun x => ?_) <;>
    · have := length_undelimit_le x
      omega

/-- Exponential-time brute-force certificate enumeration at the horizon `x.length = 2 ^ H P - 1`. -/
private lemma linHorizonAny_inO {g : ℕ → ℕ}
    (hf_pt : ComputableInPolyTime (scaleF g) encNat encUnary) :
    ∃ K_bf : ℕ, ComputableInOWithOutput (fun w : List Bool =>
        (Cslib.BitString.enumList (linCertLen g (2 * w.length + 1))).any fun v =>
          !Diagonal.verdict (universal (decodeDesc (undelimit w),
            (delimit (delimit w) ++ v).map eBit, linBudget g (2 * w.length + 1))))
      encBits encBool
      (fun w => 2 ^ (K_bf * (w.length + linCertLen g (2 * w.length + 1))))
      (fun w => 2 ^ (K_bf * (w.length + linCertLen g (2 * w.length + 1)))) := by
  have hbf_test : ComputableInPolyTime
      (fun q : List Bool × List Bool =>
        !Diagonal.verdict (universal (decodeDesc (undelimit q.1),
          (delimit (delimit q.1) ++ q.2).map eBit, linBudget g (2 * q.1.length + 1))))
      (encProd encBits encBits) encBool := by
    have hfP : ComputableInPolyTime (fun q : List Bool × List Bool => scaleF g (2 * q.1.length + 1))
        (encProd encBits encBits) encUnary :=
      hf_pt.comp (ComputableInPolyTime.unary_to_binary.comp' (by polytime))
    have hbud : ComputableInPolyTime
        (fun q : List Bool × List Bool => linBudget g (2 * q.1.length + 1))
        (encProd encBits encBits) encUnary := by
      refine (by polytime : ComputableInPolyTime
          (fun q : List Bool × List Bool =>
            (2 * q.1.length + 1 + 1) * (scaleF g (2 * q.1.length + 1) *
              scaleF g (2 * q.1.length + 1))) (encProd encBits encBits) encUnary).of_enc_eq
        fun q => ?_
      congr 1
      unfold linBudget
      ring
    have hverd : ComputableInPolyTime (fun r : List ℕ × Bool => !Diagonal.verdict r)
        eOut encBool :=
      (by polytime : ComputableInPolyTime (fun r : List ℕ × Bool =>
        r.2 && decide (r.1 = [eBit true])) eOut encBool).of_enc_eq fun r => by
          simp only [Diagonal.verdict, Bool.not_not]
    exact hverd.comp' (by polytime)
  have hℓ_bf : ComputableInPolyTime
      (fun w : List Bool => linCertLen g (2 * w.length + 1)) encBits encUnary := by
    polytime [linCertLen]
  obtain ⟨Tbf, Sbf, hTbf, hSbf, hbfO⟩ := hbf_test.exists_computableInO
  exact exists_computableInO_any_enumList hbfO hTbf hSbf hℓ_bf

private lemma fst_length_poly_inO {f : ℕ → ℕ} (hf : ComputableInPolyTime f encNat encNat) :
    ComputableInOWithOutput (fun p : List Bool × List Bool => f p.1.length)
      (encProd encBits encBits) encNat
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) :=
  (hf.nat_inO.comp
    (ComputableInOWithOutput.lengthNat.comp_linear
    (ComputableInOWithOutput.fst encBits encBits))).mono 4
    (fun p => by enc_len [Function.comp_apply])
    (fun p => by enc_len [Function.comp_apply])

/-- Time/space cost bound for the below-horizon branch of `linLazyVerifier`. -/
private def linLazyBelowCost (g : ℕ → ℕ) (d_tr dd : ℕ) (p : List Bool × List Bool) : ℕ :=
  let eP := encProd encBits encBits
  let code := undelimit (undelimit p.1)
  let rawInp := delimit (p.1 ++ [false]) ++ undelimit p.2
  let rawτ := undelimit (dropDelimited p.2)
  (eP p).length + (eP p).length +
    (((eP p).length + ((code.length + 1) ^ dd + (eP p).length) +
        ((eP p).length + (eP p).length)) +
      ((encValidTranscriptIn
          ⟨decodeDesc code, rawInp, linBudget g (p.1.length + 1), rawτ⟩).length +
        ((eDesc (decodeDesc code)).length + 1) * (rawτ.length + 1) +
        (linBudget g (p.1.length + 1) + 1) * ((eDesc (decodeDesc code)).length + 1) ^ d_tr))

/-- Branch-aware time/space cost bound for the full `linLazyVerifier`. -/
private def linLazyVerifierCost (g : ℕ → ℕ) (K_desc c_H d_tr dd K_bf : ℕ)
    (p : List Bool × List Bool) : ℕ :=
  let eP := encProd encBits encBits
  let w_desc := undelimit p.1
  let P := 2 * w_desc.length + 1
  (eP p).length +
    if !shortDescG g K_desc w_desc then (eP p).length
    else (eP p).length +
      if decide (Nat.size (p.1.length + 1) ≤ linHorizon c_H P) then
        linLazyBelowCost g d_tr dd p
      else (eP p).length +
        if decide (Nat.size p.1.length ≤ linHorizon c_H P) then
          2 ^ (K_bf * (w_desc.length + linCertLen g P)) + (eP p).length
        else (eP p).length

private lemma linLazyBelow_inO {g : ℕ → ℕ}
    (hf_bin : ComputableInPolyTime (scaleF g) encNat encNat)
    {d_tr dd : ℕ}
    (hVT : ComputableInOWithOutput (fun p : ValidTranscriptIn =>
        validTranscript p.desc p.rawIn p.budget p.rawTrace)
      encValidTranscriptIn encBool
      (fun p => (encValidTranscriptIn p).length +
        ((eDesc p.desc).length + 1) * (p.rawTrace.length + 1) +
        (p.budget + 1) * ((eDesc p.desc).length + 1) ^ d_tr)
      (fun p => (encValidTranscriptIn p).length +
        ((eDesc p.desc).length + 1) * (p.rawTrace.length + 1) +
        (p.budget + 1) * ((eDesc p.desc).length + 1) ^ d_tr))
    (hdec_inO : ComputableInOWithOutput decodeDesc encBits eDesc
      (fun w => (w.length + 1) ^ dd) (fun w => (w.length + 1) ^ dd)) :
    ComputableInOWithOutput (fun p : List Bool × List Bool =>
        decide ((undelimit p.2).length = linCertLen g (p.1.length + 1)) &&
          validTranscript (decodeDesc (undelimit (undelimit p.1)))
            (delimit (p.1 ++ [false]) ++ undelimit p.2)
            (linBudget g (p.1.length + 1)) (undelimit (dropDelimited p.2)))
      (encProd encBits encBits) encBool
      (linLazyBelowCost g d_tr dd) (linLazyBelowCost g d_tr dd) := by
  -- Phase 1: extract framed subwords `w_desc`, `code`, `v`, and `rawτ` in linear time.
  have hx := ComputableInOWithOutput.fst encBits encBits
  have hw := ComputableInOWithOutput.snd encBits encBits
  have hw_desc := hx.undelimit'
  have hcode_inO := hw_desc.undelimit'
  have hv_inO := hw.undelimit'
  have hrawτ_inO := hw.dropDelimited'.undelimit'
  -- Phase 2: compute `linCertLen g (|x| + 1)` and `linBudget g (|x| + 1)` in binary and test `|v|`.
  have hL_nat_pt : ComputableInPolyTime (fun n : ℕ => linCertLen g (n + 1)) encNat encNat := by
    have hf1 : ComputableInPolyTime (fun n : ℕ => scaleF g (n + 1)) encNat encNat :=
      hf_bin.comp (by polytime)
    unfold linCertLen
    polytime
  have hβ_nat_pt : ComputableInPolyTime (fun n : ℕ => linBudget g (n + 1)) encNat encNat := by
    have hf1 : ComputableInPolyTime (fun n : ℕ => scaleF g (n + 1)) encNat encNat :=
      hf_bin.comp (by polytime)
    have hsq : ComputableInPolyTime
        (fun n : ℕ => (n + 1 + 1) * (scaleF g (n + 1) * scaleF g (n + 1)))
        encNat encNat := by polytime
    refine hsq.of_enc_eq fun n => congrArg encNat ?_
    dsimp only [linBudget]
    ring
  have hLl := fst_length_poly_inO hL_nat_pt
  have heqNat : ComputableInOWithOutput (fun q : ℕ × ℕ => decide (q.1 = q.2))
      (encProd encNat encNat) encBool
      (fun q => (encProd encNat encNat q).length) (fun q => (encProd encNat encNat q).length) := by
    have h2 := (ComputableInOWithOutput.of_linear ComputableInDegree.natLe).comp_linear
      (((ComputableInOWithOutput.snd encNat encNat).prod
        (ComputableInOWithOutput.fst encNat encNat)).mono
        (T' := fun q => (encProd encNat encNat q).length)
        (S' := fun q => (encProd encNat encNat q).length) 2 (fun _ => by omega) (fun _ => by omega))
    exact
      (((ComputableInOWithOutput.of_linear ComputableInDegree.natLe).and' h2).of_enc_eq fun q => by
      simp only [encBool_apply, List.cons.injEq, and_true]
      by_cases h : q.1 = q.2
      · simp [h]
      · rcases lt_or_gt_of_ne h with hlt | hlt <;> simp [h, not_le.mpr hlt]).mono 4
          (fun _ => by omega) (fun _ => by omega)
  have hv_len_eq :=
    (heqNat.comp_linear ((ComputableInOWithOutput.lengthNat.comp_linear hv_inO).prod hLl)).mono
    (T' := fun p => (encProd encBits encBits p).length)
    (S' := fun p => (encProd encBits encBits p).length) 4 (fun _ => by omega) (fun _ => by omega)
  -- Phase 3: assemble `ValidTranscriptIn` and compose with `hVT`.
  have hx0 := (hx.bitsAppend' (ComputableInOWithOutput.const [false])).mono
    (T' := fun p => (encProd encBits encBits p).length)
    (S' := fun p => (encProd encBits encBits p).length) 4
    (fun _ => by enc_len) (fun _ => by enc_len)
  have hrawInp_inO := ((ComputableInOWithOutput.delimit' hx0).mono
    (T' := fun p => (encProd encBits encBits p).length)
    (S' := fun p => (encProd encBits encBits p).length) 4
    (fun _ => by enc_len) (fun _ => by enc_len)).bitsAppend' hv_inO
    |>.mono (T' := fun p => (encProd encBits encBits p).length)
      (S' := fun p => (encProd encBits encBits p).length) 4
      (fun _ => by enc_len) (fun _ => by enc_len)
  have hβ_inO := fst_length_poly_inO hβ_nat_pt
  have hdec := hdec_inO.comp hcode_inO
  have hvtIn := encValidTranscriptIn_mk_inO hdec hrawInp_inO hβ_inO hrawτ_inO
  have hbelow := hv_len_eq.and' (hVT.comp hvtIn)
  refine hbelow.mono 1 (fun _ => ?_) (fun _ => ?_)
  all_goals
    dsimp only [Function.comp_apply, linLazyBelowCost]
    omega

private lemma linLazyVerifier_inO {g : ℕ → ℕ} (K_desc c_H : ℕ)
    (hf_bin : ComputableInPolyTime (scaleF g) encNat encNat)
    {d_tr dd K_bf : ℕ}
    (hVT : ComputableInOWithOutput (fun p : ValidTranscriptIn =>
        validTranscript p.desc p.rawIn p.budget p.rawTrace)
      encValidTranscriptIn encBool
      (fun p => (encValidTranscriptIn p).length +
        ((eDesc p.desc).length + 1) * (p.rawTrace.length + 1) +
        (p.budget + 1) * ((eDesc p.desc).length + 1) ^ d_tr)
      (fun p => (encValidTranscriptIn p).length +
        ((eDesc p.desc).length + 1) * (p.rawTrace.length + 1) +
        (p.budget + 1) * ((eDesc p.desc).length + 1) ^ d_tr))
    (hdec_inO : ComputableInOWithOutput decodeDesc encBits eDesc
      (fun w => (w.length + 1) ^ dd) (fun w => (w.length + 1) ^ dd))
    (hAny : ComputableInOWithOutput (fun w : List Bool =>
        (Cslib.BitString.enumList (linCertLen g (2 * w.length + 1))).any fun v =>
          !Diagonal.verdict (universal (decodeDesc (undelimit w),
            (delimit (delimit w) ++ v).map eBit, linBudget g (2 * w.length + 1))))
      encBits encBool
      (fun w => 2 ^ (K_bf * (w.length + linCertLen g (2 * w.length + 1))))
      (fun w => 2 ^ (K_bf * (w.length + linCertLen g (2 * w.length + 1))))) :
    ComputableInOWithOutput (linLazyVerifier g K_desc c_H) (encProd encBits encBits) encBool
      (linLazyVerifierCost g K_desc c_H d_tr dd K_bf)
      (linLazyVerifierCost g K_desc c_H d_tr dd K_bf) := by
  let eP := encProd encBits encBits
  have hx := ComputableInOWithOutput.fst encBits encBits
  have hw_desc := hx.undelimit'
  have hcode_inO := hw_desc.undelimit'
  -- Phase 1: linear-time short-description and horizon tests.
  have hshort_pt : ComputableInPolyTime
      (fun q : ℕ × ℕ => !decide ((q.1 + 1) ^ K_desc ≤ scaleF g q.2))
      (encProd encNat encNat) encBool := by
    have hf2 : ComputableInPolyTime (fun q : ℕ × ℕ => scaleF g q.2)
        (encProd encNat encNat) encNat := hf_bin.comp (by polytime)
    polytime
  have hshort_inO' : ComputableInOWithOutput (fun p : List Bool × List Bool =>
      !shortDescG g K_desc (undelimit p.1)) eP encBool
      (fun p => (eP p).length) (fun p => (eP p).length) := by
    have hcl := ComputableInOWithOutput.lengthNat.comp_linear hcode_inO
    have hwl := ComputableInOWithOutput.lengthNat.comp_linear hw_desc
    refine ((hshort_pt.natPair_inO.comp (hcl.prod hwl)).of_enc_eq fun _ => rfl).mono 8
      (fun p => ?_) (fun p => ?_) <;>
    · have := length_undelimit_le p.1
      have := length_undelimit_le (undelimit p.1)
      have : p.1.length ≤ (encProd encBits encBits p).length := by enc_len
      simp only [Function.comp_apply, eP]
      omega
  have hhor1 := ((horizonTest_inO c_H 1).comp_linear hx).mono (T' := fun p => (eP p).length)
    (S' := fun p => (eP p).length) 4
    (fun _ => by
      dsimp only [eP]
      omega)
    (fun _ => by
      dsimp only [eP]
      omega)
  have hhor0 := (((horizonTest_inO c_H 0).of_enc_eq (encC := encBool)
    (g := fun x : List Bool =>
      decide (Nat.size x.length ≤ linHorizon c_H (2 * (undelimit x).length + 1)))
    fun x => by simp only [add_zero]).comp_linear hx).mono (T' := fun p => (eP p).length)
    (S' := fun p => (eP p).length) 4
    (fun _ => by
      dsimp only [eP]
      omega)
    (fun _ => by
      dsimp only [eP]
      omega)
  -- Phase 2: combine the guards with the below-horizon and at-horizon verifiers.
  have hbelow := linLazyBelow_inO hf_bin hVT hdec_inO
  have hverif := (hshort_inO'.ite (ComputableInOWithOutput.const false)
    (hhor1.ite hbelow
      (hhor0.ite (hAny.comp hw_desc).not' (ComputableInOWithOutput.const false)))).of_enc_eq
    (encC := encBool) (g := linLazyVerifier g K_desc c_H) fun p => by
      simp only [linLazyVerifier, Function.comp_apply]
      by_cases hs : shortDescG g K_desc (undelimit p.1) = true
      · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : Nat.size (p.1.length + 1) ≤ linHorizon c_H (2 * (undelimit p.1).length + 1)
        · simp [h1]
        · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : Nat.size p.1.length ≤ linHorizon c_H (2 * (undelimit p.1).length + 1)
            <;> simp [h2]
      · simp [Bool.eq_false_iff.mpr hs]
  refine hverif.mono 1 (fun _ => ?_) (fun _ => ?_)
  all_goals
    simp only [Function.comp_apply, eP, linLazyVerifierCost]
    split_ifs <;> omega

private lemma linLazy_total_bound {g : ℕ → ℕ} (hmono : Monotone g) {N₀_g C_core : ℕ}
    (hN₀_g : ∀ n, N₀_g ≤ n → 1 ≤ g n) (n : ℕ) :
    C_core * ((n + 2) * (scaleF g (n + 1)) ^ 4) ≤
      (C_core * 32 * (2 * N₀_g + 8) * (g N₀_g + 2) + 1024) * (n * g n) +
        (C_core * 32 * (2 * N₀_g + 8) * (g N₀_g + 2) + 1024) := by
  have hng1 : (n + 2) * (scaleF g (n + 1)) ^ 4 ≤ 16 * ((n + 2) * (g n + 1)) :=
    (Nat.mul_le_mul_left (n + 2) (scaleF_pow_four_le g n)).trans_eq (by ring)
  have hng2 : (n + 2) * (g n + 1) ≤ (2 * N₀_g + 8) * (g N₀_g + 2) * (n * g n + 1) := by
    by_cases hn : N₀_g ≤ n
    · have hgn : 1 ≤ g n := hN₀_g n hn
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · have hgn0 : g 0 ≤ g N₀_g := hmono (Nat.zero_le N₀_g)
        have h1 : 2 * (g 0 + 1) ≤ (2 * N₀_g + 8) * (g N₀_g + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        rw [hn0]
        nlinarith
      · have h3 : (n + 2) * (g n + 1) ≤ 6 * (n * g n) := by
          calc (n + 2) * (g n + 1) ≤ (3 * n) * (2 * g n) := Nat.mul_le_mul (by omega) (by omega)
            _ = 6 * (n * g n) := by ring
        have h4 : 6 ≤ (2 * N₀_g + 8) * (g N₀_g + 2) := by
          have hmul6 : 6 * 1 ≤ (2 * N₀_g + 8) * (g N₀_g + 2) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
        exact h3.trans ((Nat.mul_le_mul_right (n * g n) h4).trans
          (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    · have hgn : g n ≤ g N₀_g := hmono (by omega)
      have h1 : (n + 2) * (g n + 1) ≤ (2 * N₀_g + 8) * (g N₀_g + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hng3 : C_core * ((n + 2) * (scaleF g (n + 1)) ^ 4) ≤
      (C_core * 32 * (2 * N₀_g + 8) * (g N₀_g + 2)) * (n * g n + 1) := by
    calc C_core * ((n + 2) * (scaleF g (n + 1)) ^ 4)
        ≤ C_core * (16 * ((2 * N₀_g + 8) * (g N₀_g + 2) * (n * g n + 1))) :=
          Nat.mul_le_mul_left C_core (hng1.trans (Nat.mul_le_mul_left 16 hng2))
      _ ≤ C_core * (32 * ((2 * N₀_g + 8) * (g N₀_g + 2) * (n * g n + 1))) :=
          Nat.mul_le_mul_left C_core (Nat.mul_le_mul_right _ (by decide))
      _ = (C_core * 32 * (2 * N₀_g + 8) * (g N₀_g + 2)) * (n * g n + 1) := by ring
  have hmul := hng3.trans (Nat.mul_le_mul_right (n * g n + 1) (Nat.le_add_right _ 1024))
  rwa [Nat.mul_add, Nat.mul_one] at hmul

/-- Term-by-term domination bounds for the below-horizon branch of `linLazyVerifier`. -/
private structure BelowHorizonBounds (g : ℕ → ℕ) (dd d_tr ce : ℕ)
    (x w code : List Bool) : Prop where
  code_pow : (code.length + 1) ^ dd ≤ scaleF g (x.length + 1)
  desc_mul_trace :
    ((eDesc (decodeDesc code)).length + 1) * ((undelimit (dropDelimited w)).length + 1) ≤
      17 * ((ce + 1) ^ d_tr * ((x.length + 2) * (scaleF g (x.length + 1)) ^ 4))
  budget_mul_desc :
    (linBudget g (x.length + 1) + 1) * ((eDesc (decodeDesc code)).length + 1) ^ d_tr ≤
      2 * ((ce + 1) ^ d_tr * ((x.length + 2) * (scaleF g (x.length + 1)) ^ 4))
  input_len :
    (encValidTranscriptIn ⟨decodeDesc code, delimit (x ++ [false]) ++ undelimit w,
      linBudget g (x.length + 1), undelimit (dropDelimited w)⟩).length ≤
      4 * ((ce + 1) ^ d_tr * ((x.length + 2) * (scaleF g (x.length + 1)) ^ 4)) +
        128 * ((x.length + 2) * (scaleF g (x.length + 1)) ^ 4)

private lemma linLazy_belowHorizon_bounds {g : ℕ → ℕ} {dd ed d_tr ce K_desc : ℕ}
    {x w code : List Bool}
    (hd_tr1 : 1 ≤ d_tr) (hK : max dd (ed * d_tr) + 2 ≤ K_desc)
    (hce : (eDesc (decodeDesc code)).length ≤ ce * (code.length + 1) ^ ed)
    (hcode_pow : (code.length + 1) ^ K_desc ≤ scaleF g (x.length + 1))
    (hw_len : w.length = linWitLen g (x.length + 1)) :
    BelowHorizonBounds g dd d_tr ce x w code := by
  set n := x.length
  set F := scaleF g (n + 1)
  set rawInp := delimit (x ++ [false]) ++ undelimit w
  set rawτ := undelimit (dropDelimited w)
  have hF1 : 1 ≤ F := one_le_scaleF g (n + 1)
  have hF_le (k : ℕ) (hk : k ≤ 4) : F ^ k ≤ F ^ 4 := Nat.pow_le_pow_right hF1 hk
  have hF3_le_F4 : (n + 2) * F ^ 3 ≤ (n + 2) * F ^ 4 :=
    Nat.mul_le_mul_left _ (hF_le 3 (by decide))
  have hF2_le_F4 : (n + 2) * F ^ 2 ≤ (n + 2) * F ^ 4 :=
    Nat.mul_le_mul_left _ (hF_le 2 (by decide))
  have h1_le_F4 : 1 ≤ (n + 2) * F ^ 4 := Nat.mul_pos (by omega) (Nat.pow_pos hF1)
  have hn_le_F4 : n ≤ (n + 2) * F ^ 4 :=
    (by omega : n ≤ n + 2).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hF1))
  have hF_le4 : F ≤ (n + 2) * F ^ 4 := by
    have hF14 : F ≤ F ^ 4 := by simpa only [pow_one] using hF_le 1 (by decide)
    exact hF14.trans (Nat.le_mul_of_pos_left _ (by omega))
  -- Phase 1: bound `(|eDesc (decodeDesc code)| + 1) ^ d_tr` by `(ce + 1) ^ d_tr * F`.
  have hdd : (code.length + 1) ^ dd ≤ F :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans hcode_pow
  have hD1_le : (eDesc (decodeDesc code)).length + 1 ≤ (ce + 1) * (code.length + 1) ^ ed := by
    have : 1 ≤ (code.length + 1) ^ ed := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  have hD_pow : ((eDesc (decodeDesc code)).length + 1) ^ d_tr ≤ (ce + 1) ^ d_tr * F := by
    calc ((eDesc (decodeDesc code)).length + 1) ^ d_tr
        ≤ ((ce + 1) * (code.length + 1) ^ ed) ^ d_tr := Nat.pow_le_pow_left hD1_le d_tr
      _ = (ce + 1) ^ d_tr * ((code.length + 1) ^ (ed * d_tr)) := by rw [mul_pow, ← pow_mul]
      _ ≤ (ce + 1) ^ d_tr * ((code.length + 1) ^ K_desc) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
      _ ≤ (ce + 1) ^ d_tr * F := Nat.mul_le_mul_left _ hcode_pow
  have hD_lin : (eDesc (decodeDesc code)).length + 1 ≤ (ce + 1) ^ d_tr * F :=
    (Nat.le_self_pow (by omega : d_tr ≠ 0) _).trans hD_pow
  -- Phase 2: dominate each cost term by `O((ce + 1) ^ d_tr * (n + 2) * F ^ 4)`.
  have hrawτ_le : rawτ.length ≤ w.length :=
    (length_undelimit_le (dropDelimited w)).trans (length_dropDelimited_le w)
  have hv_le : (undelimit w).length ≤ w.length := length_undelimit_le w
  have hW_assoc : w.length = 16 * ((n + 2) * F ^ 3) := by
    simpa only [linWitLen, mul_assoc] using hw_len
  have hD_mul_rawτ : ((eDesc (decodeDesc code)).length + 1) * (rawτ.length + 1) ≤
      17 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 4)) := by
    have h1 : rawτ.length + 1 ≤ 17 * ((n + 2) * F ^ 3) := by
      have : 1 ≤ (n + 2) * F ^ 3 := Nat.mul_pos (by omega) (Nat.pow_pos hF1)
      omega
    calc ((eDesc (decodeDesc code)).length + 1) * (rawτ.length + 1)
        ≤ ((ce + 1) ^ d_tr * F) * (17 * ((n + 2) * F ^ 3)) := Nat.mul_le_mul hD_lin h1
      _ = 17 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 4)) := by ring
  have hβ_mul_D : (linBudget g (n + 1) + 1) * ((eDesc (decodeDesc code)).length + 1) ^ d_tr ≤
      2 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 4)) := by
    have h1 : linBudget g (n + 1) + 1 ≤ 2 * ((n + 2) * F ^ 2) := by
      have : 1 ≤ (n + 2) * F ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos hF1)
      have hbe : linBudget g (n + 1) = (n + 2) * F ^ 2 := rfl
      omega
    calc (linBudget g (n + 1) + 1) * ((eDesc (decodeDesc code)).length + 1) ^ d_tr
        ≤ (2 * ((n + 2) * F ^ 2)) * ((ce + 1) ^ d_tr * F) := Nat.mul_le_mul h1 hD_pow
      _ = 2 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 3)) := by ring
      _ ≤ 2 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 4)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hF3_le_F4)
  have harg_len : (encValidTranscriptIn
      ⟨decodeDesc code, rawInp, linBudget g (n + 1), rawτ⟩).length ≤
      4 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 4)) + 128 * ((n + 2) * F ^ 4) := by
    have hβ_sz : (encNat (linBudget g (n + 1))).length ≤ linBudget g (n + 1) := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hβ_le : linBudget g (n + 1) ≤ (n + 2) * F ^ 4 := by
      simpa only [linBudget] using hF2_le_F4
    have hD_le4 : (eDesc (decodeDesc code)).length ≤ (ce + 1) ^ d_tr * ((n + 2) * F ^ 4) :=
      (by omega : (eDesc (decodeDesc code)).length ≤ (ce + 1) ^ d_tr * F).trans
        (Nat.mul_le_mul_left _ hF_le4)
    enc_len [encValidTranscriptIn_apply, rawInp]
  exact ⟨hdd, hD_mul_rawτ, hβ_mul_D, harg_len⟩

private lemma linLazy_atHorizon_exp_le {g : ℕ → ℕ} {K_bf C_f d_f P₀ c_H n wlen : ℕ}
    (hcH : c_H = P₀ + 2)
    (hf_poly : ∀ m, scaleF g m ≤ C_f * (m + 1) ^ d_f)
    (hP₀ : ∀ b, P₀ ≤ b → K_bf * (b + b * (C_f * (b + 1) ^ d_f)) + 2 < 2 ^ b)
    (hhor1_c : ¬ Nat.size (n + 1) ≤ linHorizon c_H (2 * wlen + 1)) :
    2 ^ (K_bf * (wlen + linCertLen g (2 * wlen + 1))) ≤ n := by
  set P := 2 * wlen + 1
  have h2E_le : 2 ^ linHorizon c_H P ≤ n + 1 := by
    rw [Nat.size_le] at hhor1_c
    omega
  have h2Em1 : 2 ^ (linHorizon c_H P - 1) ≤ n := by
    have hpos : 1 ≤ linHorizon c_H P := Nat.one_le_two_pow
    have h2 : 2 * 2 ^ (linHorizon c_H P - 1) = 2 ^ linHorizon c_H P := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    have h1 : 1 ≤ 2 ^ (linHorizon c_H P - 1) := Nat.one_le_two_pow
    omega
  have hexp_lt : K_bf * (wlen + linCertLen g P) ≤ linHorizon c_H P - 1 := by
    have hbig := hP₀ (P + c_H) (by omega)
    have hL_le : linCertLen g P ≤ (P + c_H) * (C_f * (P + c_H + 1) ^ d_f) :=
      Nat.mul_le_mul (Nat.le_add_right P c_H) ((hf_poly P).trans
        (Nat.mul_le_mul_left C_f (Nat.pow_le_pow_left (by omega) d_f)))
    have hmul := Nat.mul_le_mul_left K_bf
      (by omega : wlen + linCertLen g P ≤ (P + c_H) + (P + c_H) * (C_f * (P + c_H + 1) ^ d_f))
    dsimp only [linHorizon]
    omega
  exact (Nat.pow_le_pow_right (by decide) hexp_lt).trans h2Em1

/-- Upper bound: for suitable constants `K_desc, c_H`, `linLazyLanguage g K_desc c_H` is in
`NTIME encBits (fun n => n * g n)`. -/
lemma exists_linLazyLanguage_mem_NTIME {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encNat encUnary) (hmono : Monotone g)
    (htend : Tendsto g atTop atTop) :
    ∃ K_desc c_H : ℕ, linLazyLanguage g K_desc c_H ∈ NTIME encBits (fun n => n * g n) := by
  -- Phase 1: choose the horizon shift `c_H` and description-length exponent `K_desc`.
  have hf_pt := computableInPolyTime_scaleF hg
  obtain ⟨d_tr, hd_tr1, hVT⟩ := validTranscript_inO
  obtain ⟨dd, ed, hdec_deg⟩ := exists_computableInDegree_decodeDesc
  obtain ⟨ce, hce⟩ := hdec_deg.2
  obtain ⟨K_bf, hAny⟩ := linHorizonAny_inO hf_pt
  obtain ⟨C_f, d_f, hC_f⟩ := hf_pt.polyBounded_length.exists_le
  have hf_poly (m : ℕ) : scaleF g m ≤ C_f * (m + 1) ^ d_f := by
    have h1 := hC_f m
    simp only [encUnary_apply, List.length_replicate, encNat_apply, Nat.size_eq_bits_len] at h1
    exact h1.trans (Nat.mul_le_mul_left C_f
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.size_le.mpr Nat.lt_two_pow_self) 1) d_f))
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp
    (PolynomiallyBounded.eventually_lt_two_pow
      (f := fun P => K_bf * (P + P * (C_f * (P + 1) ^ d_f)) + 2) (by fun_prop))
  let c_H : ℕ := P₀ + 2
  let K_desc : ℕ := max dd (ed * d_tr) + 2
  refine ⟨K_desc, c_H, ?_⟩
  -- Phase 2: certify unary witness length `linWitLen` and the verifier `linLazyVerifier`.
  have hf_bin : ComputableInPolyTime (scaleF g) encNat encNat :=
    ComputableInPolyTime.unary_to_binary.comp hf_pt
  have hℓ_nat_pt : ComputableInPolyTime (fun n : ℕ => linWitLen g (n + 1)) encNat encNat := by
    have hf1 : ComputableInPolyTime (fun n : ℕ => scaleF g (n + 1)) encNat encNat :=
      hf_bin.comp (by polytime)
    have h1 : ComputableInPolyTime
        (fun n : ℕ =>
          (16 * (n + 1 + 1)) * (scaleF g (n + 1) * (scaleF g (n + 1) * scaleF g (n + 1))))
        encNat encNat := by polytime
    refine h1.of_enc_eq fun n => congrArg encNat ?_
    dsimp only [linWitLen]
    ring
  have hℓ_unary :
    ComputableInOWithOutput (fun x : List Bool => linWitLen g (x.length + 1)) encBits encUnary
      (fun x => x.length + linWitLen g (x.length + 1))
      (fun x => x.length + linWitLen g (x.length + 1)) := by
    refine (ComputableInOWithOutput.natToUnary.comp
      (hℓ_nat_pt.nat_inO.comp ComputableInOWithOutput.lengthNat)).mono 4 (fun _ => ?_) (fun _ => ?_)
    all_goals
      dsimp only [Function.comp_apply]
      omega
  have hverif_eq := linLazyVerifier_inO K_desc c_H hf_bin hVT hdec_deg.inO hAny
  -- Phase 3: apply `setOf_exists_mem_NTIME` and dominate each branch by `C_core * (n + 2) * F ^ 4`.
  obtain ⟨N₀_g, hN₀_g⟩ := eventually_atTop.mp (tendsto_atTop.mp htend 1)
  let C_core : ℕ := 256 * (ce + 2) ^ d_tr + 1024
  refine setOf_exists_mem_NTIME (C := C_core * 32 * (2 * N₀_g + 8) * (g N₀_g + 2) + 1024)
    hℓ_unary hverif_eq fun x w hw_len => ?_
  refine (?_ : _ ≤ C_core * ((x.length + 2) * (scaleF g (x.length + 1)) ^ 4)).trans
    (linLazy_total_bound hmono hN₀_g x.length)
  clear hVT hdec_deg hAny hf_bin hℓ_nat_pt hℓ_unary hverif_eq
  set n := x.length with hn_def
  set F := scaleF g (n + 1) with hF_def
  have hF1 : 1 ≤ F := one_le_scaleF g (n + 1)
  have hF3_le_F4 : (n + 2) * F ^ 3 ≤ (n + 2) * F ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hF1 (by decide))
  have h1_le_F4 : 1 ≤ (n + 2) * F ^ 4 := Nat.mul_pos (by omega) (Nat.pow_pos hF1)
  have hn_le_F4 : n ≤ (n + 2) * F ^ 4 :=
    (by omega : n ≤ n + 2).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hF1))
  have hF_le4 : F ≤ (n + 2) * F ^ 4 := by
    nlinarith [Nat.pow_le_pow_right hF1 (by decide : 1 ≤ 4)]
  have hW_eq2 : linWitLen g (n + 1) = 16 * ((n + 2) * F ^ 3) := Nat.mul_assoc 16 (n + 2) (F ^ 3)
  have heP_len2 : (encProd encBits encBits (x, w)).length ≤ 36 * ((n + 2) * F ^ 3) := by
    have hF3 : 1 ≤ F ^ 3 := Nat.one_le_pow _ _ hF1
    have hW_eq : w.length = 16 * (n + 2) * F ^ 3 := hw_len
    simp only [length_encProd, encBits_apply, hW_eq]
    nlinarith
  have h512 : 512 * ((n + 2) * F ^ 4) ≤ C_core * ((n + 2) * F ^ 4) :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _ |>.trans' (by omega))
  simp only [encBits_apply, linLazyVerifierCost, linLazyBelowCost]
  cases hs : shortDescG g K_desc (undelimit x) with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    omega
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set w_desc := undelimit x with hw_desc_def
    set code := undelimit w_desc with hcode_def
    set P := 2 * w_desc.length + 1 with hP_def
    simp only [← hn_def]
    have hcode_pow : (code.length + 1) ^ K_desc ≤ F :=
      (by simpa only [shortDescG, decide_eq_true_eq] using hs :
        (code.length + 1) ^ K_desc ≤ scaleF g w_desc.length).trans
        (scaleF_mono hmono (Nat.le_succ_of_le (length_undelimit_le x)))
    by_cases hhor1_c : Nat.size (n + 1) ≤ linHorizon c_H P
    · simp only [hhor1_c, decide_true, ↓reduceIte]
      obtain ⟨hdd, hD_mul_rawτ, hβ_mul_D, harg_len⟩ := linLazy_belowHorizon_bounds hd_tr1
        (le_rfl : max dd (ed * d_tr) + 2 ≤ K_desc) (by simpa only [encBits_apply] using hce code)
        hcode_pow hw_len
      simp only [← hn_def, ← hF_def] at hdd hD_mul_rawτ hβ_mul_D harg_len
      have hpow_ce : (ce + 1) ^ d_tr ≤ (ce + 2) ^ d_tr := Nat.pow_le_pow_left (Nat.le_succ _) d_tr
      have hC_big : 256 * ((ce + 1) ^ d_tr * ((n + 2) * F ^ 4)) + 1024 * ((n + 2) * F ^ 4) ≤
          C_core * ((n + 2) * F ^ 4) := by
        dsimp only [C_core]
        nlinarith
      omega
    · simp only [hhor1_c, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hhor0_c : Nat.size n ≤ linHorizon c_H P
      · simp only [hhor0_c, decide_true, ↓reduceIte]
        have hbf_le_n := hP_def ▸ linLazy_atHorizon_exp_le rfl hf_poly hP₀ hhor1_c
        omega
      · simp only [hhor0_c, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega

end Cslib.Complexity.LinearNTIME
