/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.InfinitelyOften
public import CslibFrontier.Computability.Complexity.Classes.Oracle
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Analysis.SpecialFunctions.NthRoot
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime

/-!
# Subexponential oracle lowness (`P^(NSUBEXP ∩ coNSUBEXP) ⊆ NSUBEXP`)

This module proves that any oracle language `A` with `A ∈ NSUBEXP encBits` and `Aᶜ ∈ NSUBEXP
encBits` is low for nondeterministic subexponential time `P^A ⊆ NSUBEXP`:
`Cslib.Complexity.PWithOracle_subset_NSUBEXP`.

The simulation guesses the `t = p (|enc a|)`-bit canonical oracle reply transcript together with
`t` equal-length positive/negative `NTIME (2 ^ ⌈m ^ δ⌉₊)` certificates packed into a witness of
length `2 ^ (Nat.nthRoot r₂ |enc a| + M₁)` and replays the deterministic oracle machine. Witness
sizing and verifier time bounds follow from `Nat.eventually_mul_pow_mul_two_pow_nthRoot_le` and
`Nat.nthRoot_le_ceil_rpow`.

## Main results

* `Cslib.Complexity.PWithOracle_subset_NSUBEXP`: `P^(NSUBEXP ∩ coNSUBEXP) ⊆ NSUBEXP`.

## References

* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Filter _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

/-! ### Subexponential witness sizing and replay verifier -/

private theorem poly_eval_le_coeff_sum (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i) * (n + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private theorem eventually_poly_eval_le_pow_succ (p : Polynomial ℕ) :
    ∀ᶠ n : ℕ in atTop, p.eval n ≤ n ^ (p.natDegree + 1) := by
  set Cp : ℕ := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i
  filter_upwards [eventually_ge_atTop (max (Cp * 2 ^ p.natDegree) 1)] with n hn
  have h1 : Cp * 2 ^ p.natDegree ≤ n := le_trans (le_max_left _ _) hn
  have h2 : 1 ≤ n := le_trans (le_max_right _ _) hn
  calc p.eval n ≤ Cp * (n + 1) ^ p.natDegree := poly_eval_le_coeff_sum p n
    _ ≤ Cp * (2 * n) ^ p.natDegree :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = Cp * 2 ^ p.natDegree * n ^ p.natDegree := by rw [mul_pow, mul_assoc]
    _ ≤ n * n ^ p.natDegree := Nat.mul_le_mul_right _ h1
    _ = n ^ (p.natDegree + 1) := (pow_succ' n p.natDegree).symm

/-- Constant exponent shift `M₁` ensuring `2 ^ (Nat.nthRoot r₂ n + M₁)` accommodates a replay
transcript of length `p.eval n` plus `p.eval n` query certificates of length
`c * 2 ^ ⌈(p.eval n) ^ (1 / ((p.natDegree + 1) * r₃))⌉₊ + c` for every `n : ℕ`. -/
private theorem exists_witness_shift {r₂ r₃ : ℕ} (hr₂ : 0 < r₂) (hr₂₃ : r₂ < r₃)
    (p : Polynomial ℕ) (c : ℕ) :
    ∃ M₁ : ℕ, ∀ n : ℕ, p.eval n ≤ 2 ^ (Nat.nthRoot r₂ n + M₁) ∧
      c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ (1 / (((p.natDegree + 1) * r₃ : ℕ) : ℝ))⌉₊ + c ≤
        (2 ^ (Nat.nthRoot r₂ n + M₁) - p.eval n) / (p.eval n + 1) := by
  set Cp : ℕ := ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i
  set δ : ℝ := 1 / (((p.natDegree + 1) * r₃ : ℕ) : ℝ)
  let g (n : ℕ) : ℕ := (p.eval n + 1) * (c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + c + 1)
  have hev : ∀ᶠ n : ℕ in atTop, g n ≤ 2 ^ Nat.nthRoot r₂ n := by
    have h1 := eventually_poly_eval_le_pow_succ p
    have h2 := Nat.eventually_mul_pow_mul_two_pow_nthRoot_le hr₂ hr₂₃
      ((Cp + 1) * (3 * c + 1)) p.natDegree 1
    filter_upwards [h1, h2] with n hn1 hn2
    have hceil : ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ ≤ Nat.nthRoot r₃ n + 1 := by
      have hcast : ((p.eval n : ℕ) : ℝ) ^ δ ≤ (n : ℝ) ^ ((r₃ : ℝ)⁻¹) := by
        calc ((p.eval n : ℕ) : ℝ) ^ δ
            ≤ ((n ^ (p.natDegree + 1) : ℕ) : ℝ) ^ δ :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn1) (by positivity)
          _ = (((n : ℝ) ^ (p.natDegree + 1 : ℕ)) ^ ((((p.natDegree + 1 : ℕ) : ℝ) * r₃)⁻¹)) := by
              simp [δ, Nat.cast_pow]
          _ = (n : ℝ) ^ ((r₃ : ℝ)⁻¹) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
              congr 1; field_simp
      have hlt : ((p.eval n : ℕ) : ℝ) ^ δ < ((Nat.nthRoot r₃ n + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          hcast.trans_lt (Real.rpow_lt_natCast_nthRoot_add_one r₃ n (by omega))
      exact Nat.ceil_le.mpr hlt.le
    have hpow1 : 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ ≤ 2 * 2 ^ Nat.nthRoot r₃ n := by
      simpa [pow_succ'] using Nat.pow_le_pow_right (by norm_num) hceil
    have h1_one : 1 ≤ 2 ^ Nat.nthRoot r₃ n := Nat.one_le_two_pow
    have hleft : p.eval n + 1 ≤ (Cp + 1) * (n + 1) ^ p.natDegree := by
      have hle : p.eval n ≤ Cp * (n + 1) ^ p.natDegree := poly_eval_le_coeff_sum p n
      have hp1 : 1 ≤ (n + 1) ^ p.natDegree := Nat.one_le_pow _ _ (Nat.succ_pos n)
      nlinarith
    have hright : c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + c + 1 ≤
        (3 * c + 1) * 2 ^ Nat.nthRoot r₃ n := by nlinarith
    calc g n ≤ ((Cp + 1) * (n + 1) ^ p.natDegree) * ((3 * c + 1) * 2 ^ Nat.nthRoot r₃ n) :=
          Nat.mul_le_mul hleft hright
      _ = (Cp + 1) * (3 * c + 1) * (n + 1) ^ p.natDegree * 2 ^ (1 * Nat.nthRoot r₃ n) := by ring
      _ ≤ 2 ^ Nat.nthRoot r₂ n := hn2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let M₁ : ℕ := (Finset.range N₀).sup fun n => Nat.clog 2 (g n + 1)
  refine ⟨M₁, fun n => ?_⟩
  have hmain : g n ≤ 2 ^ (Nat.nthRoot r₂ n + M₁) := by
    by_cases hn : N₀ ≤ n
    · exact (hN₀ n hn).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
    · have hle : Nat.clog 2 (g n + 1) ≤ M₁ :=
        Finset.le_sup (f := fun m => Nat.clog 2 (g m + 1))
          (Finset.mem_range.mpr (Nat.lt_of_not_ge hn))
      have hclog := Nat.le_pow_clog Nat.one_lt_two (g n + 1)
      have hpow : 2 ^ Nat.clog 2 (g n + 1) ≤ 2 ^ (Nat.nthRoot r₂ n + M₁) :=
        Nat.pow_le_pow_right (by norm_num) (hle.trans (Nat.le_add_left _ _))
      omega
  have hple : p.eval n ≤ 2 ^ (Nat.nthRoot r₂ n + M₁) :=
    (Nat.le_succ _ |>.trans (Nat.le_mul_of_pos_right _ (by positivity))).trans hmain
  refine ⟨hple, (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr ?_⟩
  rw [Nat.succ_eq_add_one, mul_comm]
  have : (p.eval n + 1) * (c * 2 ^ ⌈((p.eval n : ℕ) : ℝ) ^ δ⌉₊ + c) + p.eval n ≤ g n := by
    dsimp only [g]; nlinarith
  omega

/-- Deterministic replay verifier for a polynomial-time oracle machine against `NSUBEXP` /
`coNSUBEXP` query verifiers `VYes` and `VNo`. A witness `w` consists of the `t = p (|enc a|)`
oracle reply bits followed by `t` equal-length certificate rows of width
`(w.length - t) / (t + 1)`. -/
private def subexpReplayVerifier {α : Type} (enc : α ↪ List Bool) {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p : Polynomial ℕ)
    (VYes VNo : List Bool × List Bool → Bool) (x : α × List Bool) : Bool :=
  let t := p.eval (enc x.1).length
  let b := (x.2.length - t) / (t + 1)
  let answers := x.2.take t
  let certs := x.2.drop t
  decide (machine.replayOutput (enc x.1) answers = [true]) &&
    (List.range t).all fun i =>
      let cfg := machine.replayPrefix (enc x.1) answers i
      if (machine.pendingQuery cfg).isSome then
        let q := machine.pendingRequest cfg
        let cert := BitString.listRow b i certs
        if answers.getD i false then VYes (q, cert) else VNo (q, cert)
      else
        !answers.getD i false

private theorem computableInPolyTime_subexpReplayVerifier {α : Type} (enc : α ↪ List Bool) {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p : Polynomial ℕ)
    {VYes VNo : List Bool × List Bool → Bool}
    (hYes : ComputableInPolyTime VYes (encProd encBits encBits) encBool)
    (hNo : ComputableInPolyTime VNo (encProd encBits encBits) encBool) :
    ComputableInPolyTime (subexpReplayVerifier enc machine p VYes VNo)
      (encProd enc encBits) encBool := by
  have hEnc : ComputableInPolyTime (fun x : α × List Bool => enc x.1)
      (encProd enc encBits) encBits :=
    (ComputableInPolyTime.of_eq (f := fun a : α => enc a) (encIn := enc) (encOut := encBits)
      fun _ => rfl).comp (.fst enc encBits)
  have harg : ComputableInPolyTime
      (fun z : (α × List Bool) × ℕ => ((enc z.1.1, z.1.2.take (p.eval (enc z.1.1).length)), z.2))
      (encProd (encProd enc encBits) encUnary) encReplayArgs := by
    polytime
  have _ := machine.replayPrefix_isQuery_pt.comp harg
  have hreq := machine.replayPrefix_pendingRequest_pt.comp harg
  have hcert : ComputableInPolyTime
      (fun z : (α × List Bool) × ℕ =>
        BitString.listRow
          ((z.1.2.length - p.eval (enc z.1.1).length) / (p.eval (enc z.1.1).length + 1))
          z.2 (z.1.2.drop (p.eval (enc z.1.1).length)))
      (encProd (encProd enc encBits) encUnary) encBits := by
    polytime
  have _ := hYes.comp (hreq.prod hcert)
  have _ := hNo.comp (hreq.prod hcert)
  polytime [subexpReplayVerifier]

open Classical in
private theorem mem_imp_exists_subexpReplayVerifier {α : Type} {enc : α ↪ List Bool}
    {A : Set (List Bool)} {L : Set α} {f : α → Bool} {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p : Polynomial ℕ)
    {VYes VNo : List Bool × List Bool → Bool} {ℓ : α → ℕ}
    (hL : ∀ a, a ∈ L ↔ f a = true)
    (hout : ∀ a, machine.replayOutput (enc a)
      (machine.oracleReplies (fun q => decide (q ∈ A)) (p.eval (enc a).length) (enc a)) =
      encBool (f a))
    (hfit : ∀ a, p.eval (enc a).length ≤ ℓ a)
    (hYes : ∀ a q, q.length ≤ p.eval (enc a).length →
      (q ∈ A ↔ ∃ w : List Bool, w.length = (ℓ a - p.eval (enc a).length) /
        (p.eval (enc a).length + 1) ∧ VYes (q, w) = true))
    (hNo : ∀ a q, q.length ≤ p.eval (enc a).length →
      (q ∈ Aᶜ ↔ ∃ w : List Bool, w.length = (ℓ a - p.eval (enc a).length) /
        (p.eval (enc a).length + 1) ∧ VNo (q, w) = true))
    {a : α} (ha : a ∈ L) :
    ∃ w : List Bool, w.length = ℓ a ∧
      subexpReplayVerifier enc machine p VYes VNo (a, w) = true := by
  classical
  set t := p.eval (enc a).length
  set b := (ℓ a - t) / (t + 1)
  have htb : t + t * b ≤ ℓ a := Nat.add_comm t (t * b) ▸ Nat.add_le_of_le_sub (hfit a)
    ((Nat.mul_le_mul_right b (Nat.le_succ t)).trans (Nat.mul_div_le _ _))
  set ans := machine.oracleReplies (fun q => decide (q ∈ A)) t (enc a)
  have hans_len : ans.length = t := machine.length_oracleReplies _ t (enc a)
  have hcan := (machine.eq_oracleReplies_iff (fun q => decide (q ∈ A)) (enc a) ans).mp
    (hans_len ▸ rfl)
  have hcert_ex : ∀ i : ℕ, ∃ c : List Bool, c.length = b ∧
      (i < t →
        (let cfg := machine.replayPrefix (enc a) ans i
         if (machine.pendingQuery cfg).isSome then
           let q := machine.pendingRequest cfg
           if ans.getD i false then VYes (q, c) else VNo (q, c)
         else !ans.getD i false) = true) := by
    intro i
    by_cases hi : i < t
    · have hci := hcan i (hans_len ▸ hi)
      set cfg := machine.replayPrefix (enc a) ans i
      cases hq : (machine.pendingQuery cfg).isSome
      · exact ⟨List.replicate b false, List.length_replicate, fun _ => by
          simp only [cfg, hq, Bool.false_eq_true, ↓reduceIte] at hci ⊢
          simp only [hci, Bool.not_false]⟩
      · set q := machine.pendingRequest cfg
        have hqlen : q.length ≤ t :=
          (machine.length_pendingRequest_replayPrefix_le (enc a) ans i).trans
            ((Nat.min_le_right _ _).trans hans_len.le)
        simp only [cfg, hq, ↓reduceIte] at hci
        by_cases hmem : q ∈ A
        · obtain ⟨c, hc_len, hc_ok⟩ := (hYes a q hqlen).mp hmem
          exact ⟨c, hc_len, fun _ => by
            simp only [cfg, hq, hci, ↓reduceIte, q, decide_eq_true hmem, hc_ok]⟩
        · obtain ⟨c, hc_len, hc_ok⟩ := (hNo a q hqlen).mp hmem
          exact ⟨c, hc_len, fun _ => by
            simp only [cfg, hq, hci, ↓reduceIte, q, decide_eq_false hmem, Bool.false_eq_true,
              hc_ok]⟩
    · exact ⟨List.replicate b false, List.length_replicate, fun h => (hi h).elim⟩
  choose cert hcert_len hcert_ok using hcert_ex
  let pad := List.replicate (ℓ a - (t + t * b)) false
  let w := ans ++ ((List.range t).flatMap cert ++ pad)
  have hflat_len : ((List.range t).flatMap cert).length = t * b := by
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => b) (fun j _ => hcert_len j),
      List.map_const', List.sum_replicate, smul_eq_mul, List.length_range]
  have hw_len : w.length = ℓ a := by
    simp only [w, pad, List.length_append, hans_len, hflat_len, List.length_replicate]
    omega
  refine ⟨w, hw_len, ?_⟩
  simp only [subexpReplayVerifier, hw_len, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  have htake : w.take t = ans := List.take_left' hans_len
  refine ⟨by rw [htake, hout a, (hL a).mp ha]; rfl, fun i hi => ?_⟩
  have hrow : BitString.listRow b i (w.drop t) = cert i := by
    rw [List.drop_left' hans_len]
    have hrow' := BitString.listRow_flatMap_append cert (List.range t)
      (fun j _ => hcert_len j) pad i (by simpa using hi)
    rwa [List.getElem_range] at hrow'
  rw [htake, hrow]
  exact hcert_ok i hi

open Classical in
private theorem exists_subexpReplayVerifier_imp_mem {α : Type} {enc : α ↪ List Bool}
    {A : Set (List Bool)} {L : Set α} {f : α → Bool} {k m : ℕ}
    (machine : MultiTapePTM k Bool (Fin m) Unit) (p : Polynomial ℕ)
    {VYes VNo : List Bool × List Bool → Bool} {ℓ : α → ℕ}
    (hL : ∀ a, a ∈ L ↔ f a = true)
    (hout : ∀ a, machine.replayOutput (enc a)
      (machine.oracleReplies (fun q => decide (q ∈ A)) (p.eval (enc a).length) (enc a)) =
      encBool (f a))
    (hfit : ∀ a, p.eval (enc a).length ≤ ℓ a)
    (hYes : ∀ a q, q.length ≤ p.eval (enc a).length →
      (q ∈ A ↔ ∃ w : List Bool, w.length = (ℓ a - p.eval (enc a).length) /
        (p.eval (enc a).length + 1) ∧ VYes (q, w) = true))
    (hNo : ∀ a q, q.length ≤ p.eval (enc a).length →
      (q ∈ Aᶜ ↔ ∃ w : List Bool, w.length = (ℓ a - p.eval (enc a).length) /
        (p.eval (enc a).length + 1) ∧ VNo (q, w) = true))
    {a : α} (hw : ∃ w : List Bool, w.length = ℓ a ∧
      subexpReplayVerifier enc machine p VYes VNo (a, w) = true) : a ∈ L := by
  classical
  set t := p.eval (enc a).length
  set b := (ℓ a - t) / (t + 1)
  rcases hw with ⟨w, hw_len, hV⟩
  simp only [subexpReplayVerifier, hw_len, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hV
  obtain ⟨hrep, hall⟩ := hV
  set ans := w.take t
  have hans_len : ans.length = t := by
    simp only [ans, List.length_take, hw_len]
    exact Nat.min_eq_left (hfit a)
  have hcan : ans = machine.oracleReplies (fun q => decide (q ∈ A)) t (enc a) := by
    rw [← hans_len, machine.eq_oracleReplies_iff]
    intro i hi
    have hi' : i < t := hans_len ▸ hi
    have hstep := hall i hi'
    set cfg := machine.replayPrefix (enc a) ans i
    cases hq : (machine.pendingQuery cfg).isSome
    · simp only [cfg, hq, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hstep ⊢
      exact hstep
    · set q := machine.pendingRequest cfg
      set c := BitString.listRow b i (w.drop t)
      have hc_len : c.length = b := BitString.length_listRow b i (w.drop t)
      have hqlen : q.length ≤ t :=
        (machine.length_pendingRequest_replayPrefix_le (enc a) ans i).trans
          ((Nat.min_le_right _ _).trans hans_len.le)
      simp only [cfg, hq, ↓reduceIte] at hstep ⊢
      cases hans_i : ans.getD i false
      · simp only [hans_i, Bool.false_eq_true, ↓reduceIte] at hstep
        exact (decide_eq_false ((hNo a q hqlen).mpr ⟨c, hc_len, hstep⟩)).symm
      · simp only [hans_i, ↓reduceIte] at hstep
        exact (decide_eq_true ((hYes a q hqlen).mpr ⟨c, hc_len, hstep⟩)).symm
  rw [hcan, hout a] at hrep
  exact (hL a).mpr (by cases hf : f a <;> simp [hf, encBool_apply] at hrep ⊢)

private theorem eventually_subexp_verifier_bound {r₁ r₂ : ℕ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {ε : ℝ} (hε : (1 : ℝ) / (r₁ : ℝ) ≤ ε) (M₁ cT dT cV dV : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      n + (cT * (n + 1) ^ dT +
        (Nat.nthRoot r₂ n + M₁ + 1) * 2 ^ (Nat.nthRoot r₂ n + M₁)) +
        cV * (2 * n + 1 + 2 ^ (Nat.nthRoot r₂ n + M₁) + 1) ^ dV ≤ 2 ^ ⌈(n : ℝ) ^ ε⌉₊ := by
  set D : ℕ := max dT dV + 1
  set K : ℕ := max dV 2
  set C : ℕ := 1 + cT + (M₁ + 1) * 2 ^ M₁ + cV * (3 * 2 ^ M₁) ^ dV
  filter_upwards [Nat.eventually_mul_pow_mul_two_pow_nthRoot_le hr₁ hr₁₂ C D K] with n hdom
  set E : ℕ := Nat.nthRoot r₂ n
  have hE_le : E ≤ n := Nat.nthRoot_le_self (by omega) n
  have h1_one : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have h1_pow : 1 ≤ (n + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hn_le : n ≤ (n + 1) ^ D * 2 ^ (K * E) :=
    (Nat.le_succ n |>.trans (Nat.le_self_pow (by omega : D ≠ 0) (n + 1))).trans
      (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
  have hcT_le : cT * (n + 1) ^ dT ≤ cT * (n + 1) ^ D * 2 ^ (K * E) :=
    ((Nat.mul_le_mul_left cT (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))).trans
      (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow))
  have hE2_le : (E + M₁ + 1) * 2 ^ (E + M₁) ≤ (M₁ + 1) * 2 ^ M₁ * (n + 1) ^ D * 2 ^ (K * E) := by
    have hlin : E + M₁ + 1 ≤ (M₁ + 1) * (n + 1) := by nlinarith
    have hpowE : 2 ^ (E + M₁) ≤ 2 ^ M₁ * 2 ^ (K * E) := by
      rw [pow_add, mul_comm (2 ^ E)]
      exact Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by omega)))
    calc (E + M₁ + 1) * 2 ^ (E + M₁)
        ≤ ((M₁ + 1) * (n + 1) ^ D) * (2 ^ M₁ * 2 ^ (K * E)) :=
          Nat.mul_le_mul (hlin.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega : D ≠ 0) _)))
            hpowE
      _ = (M₁ + 1) * 2 ^ M₁ * (n + 1) ^ D * 2 ^ (K * E) := by ring
  have hcV_le : cV * (2 * n + 1 + 2 ^ (E + M₁) + 1) ^ dV ≤
      cV * (3 * 2 ^ M₁) ^ dV * (n + 1) ^ D * 2 ^ (K * E) := by
    have hbase : 2 * n + 1 + 2 ^ (E + M₁) + 1 ≤ 3 * 2 ^ M₁ * (n + 1) * 2 ^ E := by
      have hm : 1 ≤ 2 ^ M₁ := Nat.one_le_two_pow
      have h2n : 2 * (n + 1) ≤ 2 * 2 ^ M₁ * (n + 1) * 2 ^ E := by
        calc 2 * (n + 1) = 2 * 1 * (n + 1) * 1 := by ring
          _ ≤ 2 * 2 ^ M₁ * (n + 1) * 2 ^ E := by gcongr
      have hpowM : 2 ^ (E + M₁) ≤ 2 ^ M₁ * (n + 1) * 2 ^ E := by
        rw [pow_add, mul_comm (2 ^ E)]
        calc 2 ^ M₁ * 2 ^ E = 2 ^ M₁ * 1 * 2 ^ E := by ring
          _ ≤ 2 ^ M₁ * (n + 1) * 2 ^ E := by gcongr; omega
      have h3m : 3 * 2 ^ M₁ * (n + 1) * 2 ^ E =
          2 * 2 ^ M₁ * (n + 1) * 2 ^ E + 2 ^ M₁ * (n + 1) * 2 ^ E := by ring
      omega
    calc cV * (2 * n + 1 + 2 ^ (E + M₁) + 1) ^ dV
        ≤ cV * (3 * 2 ^ M₁ * (n + 1) * 2 ^ E) ^ dV :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase dV)
      _ = cV * (3 * 2 ^ M₁) ^ dV * (n + 1) ^ dV * 2 ^ (dV * E) := by
          rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ cV * (3 * 2 ^ M₁) ^ dV * (n + 1) ^ D * 2 ^ (K * E) := by
          exact Nat.mul_le_mul
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))
            (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right E (le_max_left dV 2)))
  have hsum : n + (cT * (n + 1) ^ dT + (E + M₁ + 1) * 2 ^ (E + M₁)) +
      cV * (2 * n + 1 + 2 ^ (E + M₁) + 1) ^ dV ≤ C * (n + 1) ^ D * 2 ^ (K * E) := by
    have hrew : C * (n + 1) ^ D * 2 ^ (K * E) =
        (n + 1) ^ D * 2 ^ (K * E) + cT * (n + 1) ^ D * 2 ^ (K * E) +
          (M₁ + 1) * 2 ^ M₁ * (n + 1) ^ D * 2 ^ (K * E) +
          cV * (3 * 2 ^ M₁) ^ dV * (n + 1) ^ D * 2 ^ (K * E) := by
      dsimp only [C]; ring
    linarith
  exact (hsum.trans hdom).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.nthRoot_le_ceil_rpow hr₁.ne' hε n))

/-- **`P^(NSUBEXP ∩ coNSUBEXP) ⊆ NSUBEXP`**: if an oracle language `A` and its complement `Aᶜ`
both lie in `NSUBEXP encBits`, then every language decidable in polynomial time with oracle `A`
lies in `NSUBEXP enc`, for every instance encoding `enc`. -/
theorem PWithOracle_subset_NSUBEXP {α : Type} {enc : α ↪ List Bool} {A : Set (List Bool)}
    (hA : A ∈ NSUBEXP encBits) (hAc : Aᶜ ∈ NSUBEXP encBits) :
    PWithOracle A enc ⊆ NSUBEXP enc := by
  classical
  rintro L ⟨f, hf, hL⟩
  obtain ⟨k, m, machine, p, hout⟩ := hf.exists_replayOutput
  rw [mem_NSUBEXP_iff]
  intro ε hε
  let r₁ : ℕ := ⌈1 / ε⌉₊ + 1
  let r₂ : ℕ := r₁ + 1
  let r₃ : ℕ := r₂ + 1
  have hr₁_le : (1 : ℝ) / (r₁ : ℝ) ≤ ε := by
    have h1 : 1 / ε ≤ (r₁ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ ⌈1 / ε⌉₊)
    have h2 : 1 ≤ ε * (r₁ : ℝ) := by linarith [(div_le_iff₀ hε).mp h1]
    exact (div_le_iff₀ (by positivity)).mpr h2
  let δ : ℝ := 1 / (((p.natDegree + 1) * r₃ : ℕ) : ℝ)
  have hδ : 0 < δ := by positivity
  obtain ⟨VYes, cYes, hVYesO, hVYes⟩ := exists_verifier_of_mem_NTIME (mem_NSUBEXP_iff.mp hA δ hδ)
  obtain ⟨VNo, cNo, hVNoO, hVNo⟩ := exists_verifier_of_mem_NTIME (mem_NSUBEXP_iff.mp hAc δ hδ)
  obtain ⟨M₁, hM₁⟩ := exists_witness_shift (by positivity : 0 < r₂) (Nat.lt_succ_self r₂) p
    (max cYes cNo)
  let expFn (a : α) : ℕ := Nat.nthRoot r₂ (enc a).length + M₁
  have hexp_pt : ComputableInPolyTime expFn enc encUnary := by
    have hrt := (ComputableInPolyTime.unary_nthRoot r₂).comp
      (ComputableInPolyTime.length_bits.comp (.of_eq (f := fun a => enc a) fun _ => rfl))
    polytime
  obtain ⟨Texp, Sexp, hTexp, _, hexpO⟩ := hexp_pt.exists_computableInO
  have hℓO := ComputableInOWithOutput.unary_two_pow.comp hexpO
  have hV_pt := computableInPolyTime_subexpReplayVerifier enc machine p
    (hVYesO.computableInPolyTime (by growth_poly) (by growth_poly))
    (hVNoO.computableInPolyTime (by growth_poly) (by growth_poly))
  obtain ⟨TV, _, hTV, _, hVO⟩ := hV_pt.exists_computableInO
  obtain ⟨cT, dT, hTexp_le⟩ := hTexp.exists_le
  obtain ⟨cV, dV, hTV_le⟩ := hTV.exists_le
  have hblk (c : ℕ) (hc : c ≤ max cYes cNo) (x : α) (q : List Bool)
      (hq : q.length ≤ p.eval (enc x).length) :
      c * 2 ^ ⌈(q.length : ℝ) ^ δ⌉₊ + c ≤
        (2 ^ expFn x - p.eval (enc x).length) / (p.eval (enc x).length + 1) :=
    (Nat.add_le_add (Nat.mul_le_mul hc (Nat.pow_le_pow_right (by norm_num)
      (Nat.ceil_mono (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hq) hδ.le))))
      hc).trans (hM₁ _).2
  have hYes' x q hq := hVYes q _ (hblk cYes (le_max_left _ _) x q hq)
  have hNo' x q hq := hVNo q _ (hblk cNo (le_max_right _ _) x q hq)
  have hL_eq : L = {a | ∃ w : List Bool, w.length = 2 ^ expFn a ∧
      subexpReplayVerifier enc machine p VYes VNo (a, w) = true} := Set.ext fun a =>
    ⟨mem_imp_exists_subexpReplayVerifier machine p hL hout (fun x => (hM₁ _).1) hYes' hNo',
      exists_subexpReplayVerifier_imp_mem machine p hL hout (fun x => (hM₁ _).1) hYes' hNo'⟩
  rw [hL_eq]
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    (eventually_subexp_verifier_bound (by positivity : 0 < r₁) (by omega : r₁ < r₂) hr₁_le
      M₁ cT dT cV dV)
  refine setOf_exists_mem_NTIME_of_eventually (M₀ := M₀) (C₀ := 1) hℓO hVO fun a w hbig hw => ?_
  have h1 := hTexp_le a
  have h2 := hTV_le (a, w)
  rw [length_encProd, encBits_apply, hw] at h2
  have h3 := hM₀ (enc a).length hbig
  dsimp only [expFn, r₂] at h1 h2 h3 ⊢
  omega

-- Non-vacuity check: `PWithOracle_subset_NSUBEXP` applies to `∅`, which lies in `P ⊆ SUBEXP ⊆
-- NSUBEXP` together with its complement `Set.univ`.
private example : PWithOracle (∅ : Set (List Bool)) encBits ⊆ NSUBEXP encBits := by
  have hP_sub : ∀ {S : Set (List Bool)}, S ∈ P encBits → S ∈ NSUBEXP encBits := fun hS =>
    SUBEXP_subset_NSUBEXP <| mem_SUBEXP_iff.mpr fun ε hε => by
      obtain ⟨k, hk⟩ := mem_P_iff_exists_mem_DTIME.mp hS
      refine DTIME_mono_of_eventually_le ?_ hk
      let r : ℕ := ⌈1 / ε⌉₊ + 1
      have hr_le : (1 : ℝ) / (r : ℝ) ≤ ε := by
        have h1 : 1 / ε ≤ (r : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ ⌈1 / ε⌉₊)
        have h2 : 1 ≤ ε * (r : ℝ) := by linarith [(div_le_iff₀ hε).mp h1]
        exact (div_le_iff₀ (by positivity)).mpr h2
      filter_upwards [Nat.eventually_mul_pow_le_two_pow_nthRoot (by positivity : 0 < r) 1 k]
        with n hn
      have h1 : n ^ k ≤ 1 * (n + 1) ^ k := by simpa using Nat.pow_le_pow_left (Nat.le_succ n) k
      exact (h1.trans hn).trans
        (Nat.pow_le_pow_right (by norm_num) (Nat.nthRoot_le_ceil_rpow (by omega) hr_le n))
  exact PWithOracle_subset_NSUBEXP (hP_sub empty_mem_P) (hP_sub (by simpa using univ_mem_P))

end Cslib.Complexity
