/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Encoding.Certificate
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Languages.Slice
public import CslibFrontier.Computability.MCSP.NP

import Cslib.Computability.Circuit.Boolean.Shannon
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Complexity.Classes.HardTable.Sigma3
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lexicographically-First Hard Truth Tables and Padded `Σ₃^P ⊆ PSPACE` Kit

This module provides the shared infrastructure for diagonalizing over lexicographically least
hard Boolean truth tables (minimizing MSB-first `BitString.binaryValue`):

* `Cslib.Complexity.IsFirstHardTable`, `Cslib.Complexity.IsFirstHardTable.unique`,
  `Cslib.Complexity.exists_isFirstHardTable`, `Cslib.Complexity.slice_firstHardTableLanguage`,
  `Cslib.Complexity.complexity_tableFunction_le_slice_firstHardTable`: generic
  lexicographically-least witness predicate, uniqueness, existence, slice evaluation, and
  prefix-restriction circuit complexity transfer.
* `Cslib.Complexity.exists_shannonHard_div_of_ge`: Shannon counting witness producing `2 ^ m`-bit
  truth tables exceeding `2 ^ m / (c * (m + 1))` De Morgan gates for any `c ≥ 1` and all
  sufficiently large `m`.
* `Cslib.Complexity.qPadInEnc`, `Cslib.Complexity.certLength_budget_le_qPadLen`,
  `Cslib.Complexity.paddedFirstHardLanguage_mem_PSPACE`,
  `Cslib.Complexity.exists_decidableInTimeAndSpace_of_mem_PSPACE_pad`: generic padded
  `Σ₃^P ⊆ PSPACE` verifier and space-padding bridge shared by `EXPSPACE` and `QPSPACE` circuit
  lower-bound constructions.
-/

public section

namespace Cslib.Complexity

open Circuits Circuits.Boolean _root_.Turing.MultiTapeTM

/-! ### Lexicographically-first hard truth table predicate -/

/-- `T` is the lexicographically least truth table (by `BitString.binaryValue`) satisfying
`Hard`. -/
@[expose] def IsFirstHardTable (Hard : List Bool → Prop) (T : List Bool) : Prop :=
  Hard T ∧ ∀ T', Hard T' → BitString.binaryValue T ≤ BitString.binaryValue T'

/-- Uniqueness of the lexicographically least truth table satisfying a fixed-length predicate. -/
theorem IsFirstHardTable.unique {Hard : List Bool → Prop} {N : ℕ}
    (hlen : ∀ T, Hard T → T.length = N) {T₁ T₂ : List Bool}
    (h₁ : IsFirstHardTable Hard T₁) (h₂ : IsFirstHardTable Hard T₂) : T₁ = T₂ :=
  BitString.binaryValue_injective_of_length_eq ((hlen T₁ h₁.1).trans (hlen T₂ h₂.1).symm)
    ((h₁.2 _ h₂.1).antisymm (h₂.2 _ h₁.1))

/-- Every inhabited predicate on bit-strings has a lexicographically least witness. -/
theorem exists_isFirstHardTable {Hard : List Bool → Prop} (h : ∃ T, Hard T) :
    ∃ T, IsFirstHardTable Hard T := by
  classical
  have hex : ∃ v, ∃ T, Hard T ∧ BitString.binaryValue T = v :=
    let ⟨T, hT⟩ := h
    ⟨_, T, hT, rfl⟩
  obtain ⟨T, hT, hv⟩ := Nat.find_spec hex
  exact ⟨T, hT, fun T' hT' => hv ▸ Nat.find_min' hex ⟨T', hT', rfl⟩⟩

/-- On length `n`, if `L` is characterized by evaluating the lexicographically first `Hard`-table
on `proj w` and `T` is the unique lexicographically first `Hard n`-table (of fixed length), then
`L.slice n x = MCSP.tableValue T (proj (List.ofFn x))`. -/
theorem slice_firstHardTableLanguage {proj : List Bool → List Bool}
    {Hard : ℕ → List Bool → Prop} {L : Language Bool} {n N : ℕ} {T : List Bool}
    (hL : ∀ w, w ∈ L ↔ ∃ T', IsFirstHardTable (Hard w.length) T' ∧
      MCSP.tableValue T' (proj w) = true)
    (hlen : ∀ T', Hard n T' → T'.length = N)
    (hT : IsFirstHardTable (Hard n) T) (x : BitString n) :
    L.slice n x = MCSP.tableValue T (proj (List.ofFn x)) := by
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, hL]
  simp only [List.length_ofFn]
  exact ⟨fun ⟨T', hT', hv⟩ => hT.unique hlen hT' ▸ hv, fun hv => ⟨T, hT, hv⟩⟩

/-- Restricting inputs past the first `m n` bits to `false` recovers `MCSP.tableFunction (m n) T`
from `L.slice n`, transferring its De Morgan circuit complexity up to `+ 2` constant gates. -/
theorem complexity_tableFunction_le_slice_firstHardTable
    {m : ℕ → ℕ} {Hard : ℕ → List Bool → Prop} {L : Language Bool} {n N : ℕ} {T : List Bool}
    (hL : ∀ w, w ∈ L ↔ ∃ T', IsFirstHardTable (Hard w.length) T' ∧
      MCSP.tableValue T' (w.take (m w.length)) = true)
    (hlen : ∀ T', Hard n T' → T'.length = N)
    (hT : IsFirstHardTable (Hard n) T) (hm : m n ≤ n) :
    complexity interpretation (single (MCSP.tableFunction (m n) T)) ≤
      complexity interpretation (single (L.slice n)) + 2 := by
  let ρ : Fin n → Fin (m n) ⊕ Bool := fun j =>
    if h : j.val < m n then .inl ⟨j.val, h⟩ else .inr false
  have hsub : MCSP.tableFunction (m n) T = fun y => L.slice n (substitute ρ y) := funext fun y => by
    rw [slice_firstHardTableLanguage hL hlen hT]
    change MCSP.tableValue T (List.ofFn y) = _
    congr 1
    refine List.ext_getElem (by simp [hm]) fun i _ h₂ => ?_
    simp only [List.length_take, List.length_ofFn, Nat.min_eq_left hm] at h₂
    simp only [List.getElem_ofFn, List.getElem_take, ρ, substitute, h₂, ↓reduceDIte, Sum.elim_inl]
  exact hsub ▸ complexity_substitute_le ρ (L.slice n)

/-- For every positive divisor `c ≥ 1`, all sufficiently large arities `m` admit a `2 ^ m`-bit
truth table requiring strictly more than `2 ^ m / (c * (m + 1))` De Morgan gates. -/
theorem exists_shannonHard_div_of_ge {c : ℕ} (hc : 1 ≤ c) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∃ T : List Bool, T.length = 2 ^ m ∧
      2 ^ m / (c * (m + 1)) < complexity interpretation (single (MCSP.tableFunction m T)) := by
  obtain ⟨N₀, hN₀⟩ := Shannon.lt_complexity
  refine ⟨max N₀ 1, fun m hm => ?_⟩
  obtain ⟨f, hf⟩ := hN₀ m ((le_max_left N₀ 1).trans hm)
  have hm1 : 1 ≤ m := (le_max_right N₀ 1).trans hm
  refine ⟨List.ofFn (MCSP.truthTable m f), by simp, ?_⟩
  rw [MCSP.tableFunction_ofFn_truthTable]
  have hmul : (2 ^ m / (c * (m + 1))) * m < 2 ^ m := by
    have hdiv := Nat.div_mul_le_self (2 ^ m) (c * (m + 1))
    rcases Nat.eq_zero_or_pos (2 ^ m / (c * (m + 1))) with h0 | hp
    · rw [h0, zero_mul]; exact Nat.two_pow_pos m
    · have hstrict : m < c * (m + 1) := by nlinarith
      exact (Nat.mul_lt_mul_of_pos_left hstrict hp).trans_le hdiv
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hreal : ((2 ^ m / (c * (m + 1)) : ℕ) : ℝ) < (2 : ℝ) ^ m / m :=
    (lt_div_iff₀ hm0).mpr (by exact_mod_cast hmul)
  exact_mod_cast hreal.trans hf

/-! ### Padded `Σ₃^P ⊆ PSPACE` first-hard-table verifier -/

/-- Binary-tape encoding for padded space languages: framed input word (`encBits`, delimited by
`encProd`) followed by the unary padding length (`encUnary`). -/
abbrev qPadInEnc : List Bool × ℕ ↪ List Bool := encProd encBits encUnary

private def qPadLen (p : List Bool × ℕ) : ℕ := (qPadInEnc p).length

private theorem qPadLen_eq (p : List Bool × ℕ) : qPadLen p = 2 * p.1.length + 1 + p.2 := by
  simp only [qPadLen, qPadInEnc, length_encProd, encBits_apply, encUnary_apply,
    List.length_replicate]

private noncomputable def qTablePoly : Polynomial ℕ := Polynomial.X

private noncomputable def qCertPoly : Polynomial ℕ :=
  Polynomial.X + (Polynomial.X + Polynomial.X) +
    Polynomial.X * (3 + 2 * (Polynomial.X + Polynomial.X))

private theorem eval_qCertPoly (L : ℕ) : qCertPoly.eval L = certLength L L := by
  simp [qCertPoly, certLength]

/-- For any arity schedule `arity`, `certLength (arity |x|) (MCSP.budget (arity |x|)
(2 ^ arity |x| / (arity |x| + 1)))` is bounded by `certLength L L` where
`L = (qPadInEnc (x, 2 ^ arity |x|)).length`. -/
theorem certLength_budget_le_qPadLen (arity : ℕ → ℕ) (x : List Bool) :
    certLength (arity x.length)
        (MCSP.budget (arity x.length) (2 ^ arity x.length / (arity x.length + 1))) ≤
      certLength (qPadInEnc (x, 2 ^ arity x.length)).length
        (qPadInEnc (x, 2 ^ arity x.length)).length := by
  have hL : (qPadInEnc (x, 2 ^ arity x.length)).length =
      2 * x.length + 1 + 2 ^ arity x.length := qPadLen_eq _
  have hm : arity x.length ≤ (qPadInEnc (x, 2 ^ arity x.length)).length := by
    have h1 : arity x.length ≤ 2 ^ arity x.length := Nat.lt_two_pow_self.le
    omega
  have hs : MCSP.budget (arity x.length) (2 ^ arity x.length / (arity x.length + 1)) ≤
      (qPadInEnc (x, 2 ^ arity x.length)).length :=
    (Nat.min_le_left _ _).trans ((Nat.div_le_self _ _).trans (by omega))
  unfold certLength
  gcongr

/-- **Padded first-hard-table relation lies in `PSPACE`**: given a poly-time unary arity
`arity`, poly-time threshold `thresh`, hardness predicate `Hard` supported on length-`N` truth
tables, and a sound and complete poly-time refuter `ver` with certificate length at most
`certLength L L` (where `L = (qPadInEnc (x, 2 ^ arity |x|)).length`), the padded first-hard-table
relation belongs to `PSPACE qPadInEnc` via `Σ₃^P ⊆ PSPACE`. -/
theorem paddedFirstHardLanguage_mem_PSPACE
    {arity : ℕ → ℕ} {thresh : ℕ → ℕ → ℕ}
    {Hard : ℕ → ℕ → List Bool → Prop}
    {ver : (List Bool × ℕ) × List Bool → Bool}
    (harity_pt : ComputableInPolyTime (fun x : List Bool => arity x.length) encBits encUnary)
    (hthresh_pt : ComputableInPolyTime (fun p : List Bool × ℕ => thresh p.1.length p.2)
      qPadInEnc encNat)
    (hver_pt : ComputableInPolyTime ver (encProd (encProd encBits encNat) encBits) encBool)
    (hHard_len : ∀ n N T, Hard n N T → T.length = N)
    (hsound : ∀ n T w, T.length = 2 ^ arity n →
      ver ((T, thresh n (2 ^ arity n)), w) = true → ¬ Hard n (2 ^ arity n) T)
    (hcomplete : ∀ x T, T.length = 2 ^ arity x.length →
      ¬ Hard x.length (2 ^ arity x.length) T →
      ∃ u : List Bool,
        u.length ≤ certLength (qPadInEnc (x, 2 ^ arity x.length)).length
          (qPadInEnc (x, 2 ^ arity x.length)).length ∧
        ∀ extra, ver ((T, thresh x.length (2 ^ arity x.length)), u ++ extra) = true) :
    ({p : List Bool × ℕ | p.2 = 2 ^ arity p.1.length ∧
      ∃ T, IsFirstHardTable (Hard p.1.length p.2) T ∧
        MCSP.tableValue T (p.1.take (arity p.1.length)) = true} : Set (List Bool × ℕ)) ∈
      PSPACE qPadInEnc := by
  open ComputableInPolyTime in
  refine SigmaP_subset_PSPACE 3 (firstHardSigma3_mem_SigmaP_three
    (enc := qPadInEnc)
    (chk := fun p => decide (p.2 = 2 ^ arity p.1.length))
    (tableLen := fun p => p.2) (tablePoly := qTablePoly) (certPoly := qCertPoly)
    (proj := fun p => p.1.take (arity p.1.length))
    (refuter := fun p T c => ver ((T, thresh p.1.length p.2), c))
    (Hard := fun p T => Hard p.1.length p.2 T)
    (fun p => by simp only [Set.mem_ofPred_eq, decide_eq_true_eq, IsFirstHardTable])
    ((unary_to_binary.comp (snd encBits encUnary)).decide_eq'
      (binary_two_pow.comp (harity_pt.comp (fst encBits encUnary))))
    (snd encBits encUnary)
    (bitsTakeWithInput (fst encBits encUnary) (harity_pt.comp (fst encBits encUnary)))
    (fun hT hc => hver_pt.comp' ((hT.prod (hthresh_pt.comp (fst qPadInEnc encBits))).prod hc))
    (fun p _ => by
      simp only [qTablePoly, Polynomial.eval_X]
      change p.2 ≤ qPadLen p; rw [qPadLen_eq]; omega)
    (fun p T _ hH => hHard_len p.1.length p.2 T hH)
    (fun p T w hchk hlen hV => by
      have hN : p.2 = 2 ^ arity p.1.length := of_decide_eq_true hchk
      rw [hN] at hlen hV ⊢
      exact hsound p.1.length T w hlen hV)
    (fun p T hchk hlen hnot => by
      have hN : p.2 = 2 ^ arity p.1.length := of_decide_eq_true hchk
      obtain ⟨u, hu, hV⟩ := hcomplete p.1 T (hN ▸ hlen) (hN ▸ hnot)
      refine ⟨u, ?_, fun extra => ?_⟩
      · rw [eval_qCertPoly]
        have hp_eq : p = (p.1, 2 ^ arity p.1.length) := Prod.ext rfl hN
        exact hp_eq.symm ▸ hu
      · rw [hN]; exact hV extra))

/-- **Generic space padding from `PSPACE qPadInEnc`**: for any polynomial-time unary-computable
exponent `ν : List Bool → ℕ`, substituting `N = 2 ^ ν x` into a `PSPACE qPadInEnc` language is
decidable in space `K * ((|x| + 1) ^ E * 2 ^ (E * ν x))`. -/
theorem exists_decidableInTimeAndSpace_of_mem_PSPACE_pad
    {B : Set (List Bool × ℕ)} {ν : List Bool → ℕ}
    (hν : ComputableInPolyTime ν encBits encUnary)
    (hB : B ∈ PSPACE qPadInEnc) :
    ∃ (K E : ℕ) (t : List Bool → ℕ),
      DecidableInTimeAndSpace {x : List Bool | (x, 2 ^ ν x) ∈ B} encBits t
        (fun x => K * ((x.length + 1) ^ E * 2 ^ (E * ν x))) := by
  classical
  obtain ⟨f, hfPS, hfB⟩ := mem_PSPACE.mp hB
  obtain ⟨Sf, hSf, hfS⟩ := hfPS.exists_inSpace
  obtain ⟨cf, df, hcf⟩ := hSf.exists_le
  obtain ⟨C, D, hpadO⟩ :=
    ComputableInPolyTime.exists_computableInO_pad (f := id)
      (ComputableInPolyTime.id' (encIn := qPadInEnc)) hν
  obtain ⟨t, c, hc, -⟩ := hfS.comp (ComputableInSpaceWithOutput.of_inO hpadO)
  set E := max D df
  set K := c * (C + cf * 4 ^ df + 1)
  have hfx : (fun x : List Bool => f (x, 2 ^ ν x)) =
      indicator {x : List Bool | (x, 2 ^ ν x) ∈ B} := by
    funext x
    rw [Bool.eq_iff_iff, ← hfB (x, 2 ^ ν x)]
    simp [indicator]
  dsimp only [id_eq] at hc
  rw [hfx] at hc
  have hc' : ComputableInTimeAndSpace
      (indicator {x : List Bool | (x, 2 ^ ν x) ∈ B}) encBits encBool t
      (fun x => K * ((x.length + 1) ^ E * 2 ^ (E * ν x))) :=
    hc.mono (fun _ => le_rfl) fun x => by
      set n := x.length
      have hpos_n : 1 ≤ n + 1 := Nat.succ_pos n
      have hpos_pow : 1 ≤ 2 ^ ν x := Nat.one_le_two_pow
      have hE_base : 1 ≤ (n + 1) ^ E * 2 ^ (E * ν x) :=
        Nat.mul_pos (Nat.pow_pos hpos_n) (Nat.two_pow_pos _)
      have h1 : 2 ^ (D * ν x) * (n + 1) ^ D ≤ (n + 1) ^ E * 2 ^ (E * ν x) := by
        rw [Nat.mul_comm (2 ^ (D * ν x))]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hpos_n (le_max_left D df))
          (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_left D df)))
      have hlen : (qPadInEnc (x, 2 ^ ν x)).length = 2 * n + 1 + 2 ^ ν x := qPadLen_eq _
      have hbase : 2 * n + 1 + 2 ^ ν x + 1 ≤ 4 * ((n + 1) * 2 ^ ν x) := by
        have hn_mul : n + 1 ≤ (n + 1) * 2 ^ ν x := Nat.le_mul_of_pos_right _ hpos_pow
        have hp_mul : 2 ^ ν x ≤ (n + 1) * 2 ^ ν x := Nat.le_mul_of_pos_left _ hpos_n
        omega
      have hpow : (2 * n + 1 + 2 ^ ν x + 1) ^ df ≤ 4 ^ df * ((n + 1) ^ E * 2 ^ (E * ν x)) := by
        calc (2 * n + 1 + 2 ^ ν x + 1) ^ df
            ≤ (4 * ((n + 1) * 2 ^ ν x)) ^ df := Nat.pow_le_pow_left hbase df
          _ = 4 ^ df * ((n + 1) ^ df * (2 ^ ν x) ^ df) := by rw [Nat.mul_pow, Nat.mul_pow]
          _ = 4 ^ df * ((n + 1) ^ df * 2 ^ (df * ν x)) := by rw [← pow_mul, Nat.mul_comm (ν x)]
          _ ≤ 4 ^ df * ((n + 1) ^ E * 2 ^ (E * ν x)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul
                (Nat.pow_le_pow_right hpos_n (le_max_right D df))
                (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (le_max_right D df))))
      have hSf_le : Sf (x, 2 ^ ν x) ≤ cf * 4 ^ df * ((n + 1) ^ E * 2 ^ (E * ν x)) :=
        (hlen ▸ hcf (x, 2 ^ ν x)).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cf hpow)
      have hC : C * 2 ^ (D * ν x) * (n + 1) ^ D ≤ C * ((n + 1) ^ E * 2 ^ (E * ν x)) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C h1
      have hinner : C * 2 ^ (D * ν x) * (n + 1) ^ D + Sf (x, 2 ^ ν x) + 1 ≤
          (C + cf * 4 ^ df + 1) * ((n + 1) ^ E * 2 ^ (E * ν x)) := by nlinarith
      exact (Nat.mul_le_mul_left c hinner).trans_eq (by dsimp only [K]; ring)
  obtain ⟨kM, State, hfin, tm, htm⟩ := hc'
  exact ⟨K, E, t, kM, State, hfin, tm, htm⟩

end Cslib.Complexity
