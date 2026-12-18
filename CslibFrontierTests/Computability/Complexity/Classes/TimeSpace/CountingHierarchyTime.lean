/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.CountingHierarchyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists

/-!
# Tests for `MajQuant` and `MajKTIME`

Non-vacuous strict-majority witnesses (verifying tie rejection and complementation), combinatorial
quantifier laws including boundary weighted-sum threshold checks, an infinite injective family of
polynomial levels with exact `MajKTIME 1 = PPTIME` agreement, and concrete rational/polynomial
slowdown witnesses.
-/

public section

namespace Cslib.Complexity.Tests.CountingHierarchyTime

open _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Concrete `MajQuant` strict-majority, tie-rejection, and quantifier witnesses -/

/-- Predicate on 2-bit strings accepting 3 of 4 strings (`[false, true]`, `[true, false]`,
`[true, true]`). -/
private def atLeastOneTrue (w : List Bool) : Prop :=
  w.any id = true

/-- Predicate on 2-bit strings accepting exactly 2 of 4 strings (`head = true`, exact tie). -/
private def firstBitTrue (w : List Bool) : Prop :=
  w.headD false = true

/-- Strict majority holds when 3 of 4 2-bit strings satisfy the predicate. -/
example : MajQuant [2] atLeastOneTrue := by
  classical
  unfold MajQuant
  have hcard :
      (@Finset.filter (Fin 2 → Bool)
        (fun u => MajQuant [] fun w => atLeastOneTrue (List.ofFn u ++ w))
        (fun _ => Classical.propDecidable _) Finset.univ).card = 3 := by
    have hdec :
        (@Finset.filter (Fin 2 → Bool)
          (fun u => MajQuant [] fun w => atLeastOneTrue (List.ofFn u ++ w))
          (fun _ => Classical.propDecidable _) Finset.univ) =
        Finset.univ.filter (fun u : Fin 2 → Bool => (List.ofFn u).any id = true) := by
      ext u
      simp [MajQuant, atLeastOneTrue]
    rw [hdec]
    decide
  rw [hcard]
  decide

private theorem not_MajQuant_firstBitTrue : ¬MajQuant [2] firstBitTrue := by
  classical
  unfold MajQuant
  have hcard :
      (@Finset.filter (Fin 2 → Bool)
        (fun u => MajQuant [] fun w => firstBitTrue (List.ofFn u ++ w))
        (fun _ => Classical.propDecidable _) Finset.univ).card = 2 := by
    have hdec :
        (@Finset.filter (Fin 2 → Bool)
          (fun u => MajQuant [] fun w => firstBitTrue (List.ofFn u ++ w))
          (fun _ => Classical.propDecidable _) Finset.univ) =
        Finset.univ.filter (fun u : Fin 2 → Bool => (List.ofFn u).headD false = true) := by
      ext u
      simp [MajQuant, firstBitTrue]
    rw [hdec]
    decide
  rw [hcard]
  decide

/-- Complementation via `MajQuant_not_singleton` flips the rejected tie predicate `firstBitTrue`
into an accepted 4-bit strict majority. -/
example : MajQuant [2 + 2] (fun w =>
    match w with
    | b₁ :: b₂ :: u =>
      if b₁ then (if b₂ then u = List.replicate 2 false else True) else ¬firstBitTrue u
    | _ => False) :=
  (MajQuant_not_singleton 2 firstBitTrue).mpr not_MajQuant_firstBitTrue

/-- Concrete conjunction check via `MajQuant_and`. -/
example : MajQuant [1] (fun w => if w.headD false then (2 + 2 = 4) else (3 < 5)) :=
  (MajQuant_and _ _).mpr ⟨rfl, by decide⟩

example : ¬MajQuant [1] (fun w => if w.headD false then (2 + 2 = 4) else (5 < 3)) := by
  rw [MajQuant_and]
  decide

/-- Concrete bounded universal check via `MajQuant_forall_bounded` (`B = 3 ≤ 2 ^ 2`). -/
example : MajQuant [2 + 1] (fun w =>
    match w with
    | s :: u => if s then ofBits u < 2 ^ 2 - 3 + 1 else (ofBits u < 3 ∧ ofBits u * ofBits u < 10)
    | [] => False) :=
  (MajQuant_forall_bounded (b := 2) (B := 3) (by decide) (by decide) (fun i => i * i < 10)).mpr
    fun i hi => by interval_cases i <;> decide

/-- Concrete existential check via `MajQuant_exists` (including multiple witnesses, verifying no
uniqueness assumption is required). -/
example : MajQuant [2 + 1] (fun w =>
    match w with
    | s :: u => if s then True else u.headD false = true
    | [] => False) :=
  (MajQuant_exists 2 (fun u => u.headD false = true)).mpr ⟨[true, false], rfl, rfl⟩

/-- Concrete weighted-sum threshold check via `MajQuant_threshold_sum`, including a boundary term
achieving equality `f (fun _ => true) = 2 ^ 2 = 4`: sum over `Fin 2 → Bool` is
`1 + 2 + 2 + 4 = 9`. -/
example : MajQuant [5] (fun w =>
    match w with
    | s :: rest =>
      if (9 : ℕ) = 0 then True
      else if 2 ^ (2 + 2) < 9 then False
      else if s then ofBits rest < 2 ^ (2 + 2) - 9 + 1
      else ofBits (rest.drop 2) <
        ((if (rest.take 2).getD 0 false then 2 else 1) +
         (if (rest.take 2).getD 1 false then (if (rest.take 2).getD 0 false then 2 else 1) else 0))
    | [] => False) := by
  let f : (Fin 2 → Bool) → ℕ := fun u =>
    (if u 0 then 2 else 1) + (if u 1 then (if u 0 then 2 else 1) else 0)
  have hf : ∀ u, f u ≤ 2 ^ 2 := fun u => by
    dsimp only [f]
    cases u 0 <;> cases u 1 <;> decide
  have hsum : 9 ≤ ∑ u : Fin 2 → Bool, f u := by
    have heval : ∑ u : Fin 2 → Bool, f u = 9 := by decide
    omega
  exact (MajQuant_threshold_sum f hf 9).mpr hsum

/-! ### 2. Infinite injective family of polynomial `MajKTIME` / `PPTIME` witnesses -/

/-- Non-trivial language of bitstrings whose length is nonzero and first bit is `true`. -/
def nonemptyStartsTrue : Set (List Bool) :=
  {x | x.headD false = true}

example : [true] ∈ nonemptyStartsTrue := rfl
example : [false] ∉ nonemptyStartsTrue := by simp [nonemptyStartsTrue]

/-- `nonemptyStartsTrue` belongs to `MajKTIME (k + 1) encBits ((n + 1) ^ d)` for all `k, d`. -/
theorem nonemptyStartsTrue_mem_MajKTIME_succ (k d : ℕ) :
    nonemptyStartsTrue ∈ MajKTIME (k + 1) encBits (fun n => (n + 1) ^ d) := by
  have hhead : ComputableInOWithOutput (fun p : List Bool × List Bool => p.1.headD false)
      (encProd encBits encBits) encBool
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) := by
    have h1 : ComputableInOWithOutput (fun x : List Bool => x.headD false) encBits encBool
        (fun x => x.length) (fun x => x.length) := by
      let tr : Transducer Bool (Option Bool) :=
        ⟨Option.none,
          fun q b => match q with
            | none => (some b, [b])
            | some b₀ => (some b₀, []),
          fun q => match q with
            | none => [false]
            | some _ => [],
          fun q b => by cases q <;> simp,
          fun q => by cases q <;> simp⟩
      have hdeg : ComputableInDegree (fun x : List Bool => x.headD false) encBits encBool 1 1 :=
        ComputableInDegree.of_transducer tr
          fun x => by
            cases x with
            | nil => rfl
            | cons b xs =>
              have hrun : ∀ (b₀ : Bool) (ys : List Bool), tr.run (some b₀) ys = [] := by
                intro b₀ ys
                induction ys with
                | nil => rfl
                | cons _ _ ih => simp [tr, Transducer.run_cons, ih]
              simp only [encBool_apply, encBits_apply, List.headD_cons, Transducer.run_cons,
                tr, hrun b xs, List.append_nil]
      exact (ComputableInOWithOutput.of_linear hdeg).mono 1 (fun _ => by simp) fun _ => by simp
    have hc := h1.comp (ComputableInOWithOutput.fst encBits encBits)
    refine hc.mono 4 (fun p => ?_) (fun p => ?_) <;>
      · have hlen : (encProd encBits encBits p).length = 2 * p.1.length + 1 + p.2.length := by
          rw [length_encProd, encBits_apply, encBits_apply]
        change (encProd encBits encBits p).length + p.1.length ≤ _
        rw [hlen]
        omega
  refine mem_MajKTIME_succ_iff.mpr ⟨fun p => p.1.headD false, 0, 1, hhead, fun x L _ => ?_⟩
  have hconst : ∀ (m : ℕ), MajQuant (List.replicate m L) (fun _ => x.headD false = true) ↔
      x.headD false = true := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ]
      have h1 := MajQuant_dummy_block L (List.replicate m L) (fun _ => x.headD false = true)
      exact h1.trans ih
  exact (hconst (k + 1)).symm

/-- Infinite injective parameter family witnessing `MajKTIME 1 = PPTIME` across all polynomial
degrees `d ≥ 1`. -/
def polyClockFamily (d : ℕ) : ℕ → ℕ := fun n => (n + 1) ^ (d + 1)

/-- The polynomial clock family is injective in the degree parameter. -/
theorem polyClockFamily_injective : Function.Injective polyClockFamily := by
  intro d₁ d₂ h
  have h2 := congrFun h 1
  simp only [polyClockFamily] at h2
  have hpow : (2 : ℕ) ^ (d₁ + 1) = 2 ^ (d₂ + 1) := h2
  have hinj := Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) hpow
  omega

example (d : ℕ) :
    MajKTIME 1 encBits (polyClockFamily d) = PPTIME encBits (polyClockFamily d) :=
  MajKTIME_one_eq_PPTIME (timeConstructible_succ_pow (d + 1))
    (fun n => (Nat.le_succ n).trans (Nat.le_self_pow (Nat.succ_ne_zero d) (n + 1)))

example (d : ℕ) :
    nonemptyStartsTrue ∈ PPTIME encBits (polyClockFamily d) := by
  unfold polyClockFamily
  rw [← MajKTIME_one_eq_PPTIME (timeConstructible_succ_pow (d + 1))
    (fun n => (Nat.le_succ n).trans (Nat.le_self_pow (Nat.succ_ne_zero d) (n + 1)))]
  exact nonemptyStartsTrue_mem_MajKTIME_succ 0 (d + 1)

/-- Concrete slowdown witness: given any `MajKTIME 2 encBits id ⊆ PPTIME encBits t'` with
`t' m ^ 2 ≤ C * (m + 1) ^ 3`, `MajKTIME_succ_pow_subset_PPTIME_succ_pow` cleanly fires on
`r = 2, a = 1, p = 3, q = 2, b = 3` (`1 * 3^2 = 9 ≤ 12 = 3 * 2^2`), placing `nonemptyStartsTrue`
in `PPTIME encBits ((n + 1) ^ 3)`. -/
example {t' : ℕ → ℕ} {C : ℕ}
    (h2 : MajKTIME 2 encBits id ⊆ PPTIME encBits t')
    (ht' : ∀ m, t' m ^ 2 ≤ C * (m + 1) ^ 3) :
    nonemptyStartsTrue ∈ PPTIME encBits (fun n => (n + 1) ^ 3) :=
  MajKTIME_succ_pow_subset_PPTIME_succ_pow h2 ht' (by decide) (by decide) 2 1 3
    (by decide) (by decide) (nonemptyStartsTrue_mem_MajKTIME_succ 2 1)

/-- Concrete rational-exponent slowdown witness on `E = 3, D = 2, p = 3, q = 2, r = 1, b = 3`
(`3 * 3 = 9 ≤ 12 = 3 * (2 * 2)`). -/
example {t' : ℕ → ℕ} {C : ℕ}
    (h2 : MajKTIME 2 encBits id ⊆ PPTIME encBits t')
    (ht' : ∀ m, t' m ^ 2 ≤ C * (m + 1) ^ 3) :
    nonemptyStartsTrue ∈ PPTIME encBits (fun n => (n + 1) ^ 3) :=
  MajKTIME_rational_subset_PPTIME_succ_pow h2 ht' (by decide) (by decide)
    (t₀ := fun n => n + 1) (E := 3) (D := 2) (K := 1)
    (fun n => by
      simp only [one_mul]
      exact Nat.pow_le_pow_right (Nat.succ_pos n) (by decide))
    (by decide) (by decide) (r := 1) (b := 3) (by decide)
    (by
      have h1 := nonemptyStartsTrue_mem_MajKTIME_succ 1 1
      simpa only [pow_one] using h1)

end Cslib.Complexity.Tests.CountingHierarchyTime
