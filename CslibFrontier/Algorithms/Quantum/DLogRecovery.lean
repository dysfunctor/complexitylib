/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Quantum.OrderRecovery
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# From two phase estimates to a discrete logarithm

The classical post-processing of Shor's algorithm for discrete logarithms ([Shor][Shor1997], §6),
for Kitaev's circuit with two blocks of tests
(`Cslib.Quantum.exists_kitaevRegDiscreteLog_phaseDecode`).
Let `g` have order `r > 0` modulo `N` and `h ≡ g ^ ℓ (mod N)`. The first phase estimate `θ₁` is
close to `s / r` with `s` coprime to `r`, and the second `θ₂` is close to `(s ℓ mod r) / r`.

The continued-fraction recovery of `Cslib.Quantum.exists_recoverDyadic_phaseCell` returns `s / r`
on the cell of `θ₁` or a neighbour. From a fraction `s / r`, `round (θ₂ r) mod r` is `s ℓ mod r`,
and multiplying by `s⁻¹ mod r` gives `ℓ mod r`. `Cslib.Quantum.selectLeastLog` filters a list of
candidates by `g ^ ℓ' ≡ h (mod N)` and returns the minimum, so whenever `ℓ mod r` appears in the
list it returns `ℓ mod r` exactly (`Cslib.Quantum.selectLeastLog_eq_mod_orderOf`).
`Cslib.Quantum.dlogCandidate` applies `selectLeastLog` to the three cells, returning the exact
least discrete logarithm `ℓ mod r` (`Cslib.Quantum.dlogCandidate_eq_mod_orderOf`). Both are
computable in polynomial time (`Cslib.Quantum.selectLeastLog_polyTime`,
`Cslib.Quantum.dlogCandidate_polyTime`).

**Scope.** Part of the discrete-logarithm step of the Shor plan (issue 20506). The order `r` is
never output, only the least discrete logarithm `ℓ mod r`.

## Main definitions

* `Cslib.Quantum.isLog`: the check `g ^ ℓ ≡ h (mod N)`.
* `Cslib.Quantum.selectLeastLog`: the smallest candidate in a list passing `g ^ ℓ ≡ h (mod N)`.
* `Cslib.Quantum.dlogCandidate`: the least logarithm from two phase estimates.

## Main results

* `Cslib.Quantum.selectLeastLog_eq_mod_orderOf`: selecting the minimum valid candidate returns
  `ℓ % orderOf (g : ZMod N)` whenever it appears in the list.
* `Cslib.Quantum.dlogCandidate_eq_mod_orderOf`: the post-processing recovers the exact least
  discrete logarithm on close phase estimates.
* `Cslib.Quantum.dlogCandidate_lt`: the output is below `N`.
* `Cslib.Quantum.isLog_polyTime`: the check is polynomial-time.
* `Cslib.Quantum.selectLeastLog_polyTime`, `Cslib.Quantum.dlogCandidate_polyTime`: the selector
  and post-processing are polynomial-time.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §6
-/

public section

namespace Cslib.Quantum

open Turing.MultiTapeTM Cslib.ForMathlib.Rat

/-- The distance of `x` to the nearest integer: the norm of `x` on the unit circle. -/
local notation "‖" x "‖ₒ" => ‖((x : ℝ) : UnitAddCircle)‖

/-- The logarithm from a fraction `q = s / r` and a phase `θ₂` close to `(s ℓ mod r) / r`:
`(round (θ₂ r) mod r) · s⁻¹ mod r`. -/
private def logOfFraction (θ₂ q : ℚ) : ℕ :=
  (round (θ₂ * q.den) % (q.den : ℤ)).toNat * BinaryGcd.modInv q.num.toNat q.den % q.den

/-- The check of a logarithm: `g ^ ℓ ≡ h (mod N)`. -/
@[expose] def isLog (N g h ℓ : ℕ) : Bool :=
  powMod N g ℓ == h % N

/-- The logarithm candidate from cell `c` of the first phase, else `0`. -/
private def cellLog (N : ℕ) (θ₂ : ℚ) (c : ℕ) : ℕ :=
  ((recoverDyadic N c).map (logOfFraction θ₂)).getD 0

/-- Select the smallest candidate `c` in `cands` satisfying `g ^ c ≡ h (mod N)`, or `0` if none
passes. -/
def selectLeastLog (N g h : ℕ) (cands : List ℕ) : ℕ :=
  ((cands.filter (isLog N g h)).min?).getD 0

/-- **Shor's classical post-processing for discrete logarithms.** From phase estimates `θ₁` and
`θ₂`, recover candidate fractions `s / r` from the cell of `θ₁` and its two neighbours, and return
the smallest `logOfFraction θ₂ (s / r)` that passes the check `isLog N g h`, else `0`. -/
def dlogCandidate (N g h : ℕ) (θ₁ θ₂ : ℚ) : ℕ :=
  selectLeastLog N g h
    [cellLog N θ₂ (phaseCell N θ₁ 0),
     cellLog N θ₂ (phaseCell N θ₁ 1),
     cellLog N θ₂ (phaseCell N θ₁ (recoveryScale N - 1))]

/-- The check is `g ^ ℓ = h` in `ZMod N`. -/
theorem isLog_iff {N g h ℓ : ℕ} (hN : N ≠ 0) : isLog N g h ℓ = true ↔ (g : ZMod N) ^ ℓ = h := by
  rw [isLog, beq_iff_eq, powMod_of_ne_zero hN, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow]

/-- **The logarithm from the right fraction.** For `0 < r` and `s` coprime to `r`, if `θ₂` is
within `δ` of `(s ℓ mod r) / r` on the circle with `r δ < 1 / 2`, then
`logOfFraction θ₂ (s / r) = ℓ % r`. -/
private theorem logOfFraction_eq_mod {r s ℓ : ℕ} (hr : 0 < r) (hcop : Nat.Coprime s r) {θ₂ : ℚ}
    {δ : ℝ} (hθ : ‖(θ₂ : ℝ) - (s * ℓ % r : ℕ) / r‖ₒ ≤ δ) (hδ : r * δ < 1 / 2) :
    logOfFraction θ₂ ((s : ℚ) / r) = ℓ % r := by
  have hr0 : (0 : ℚ) < r := Nat.cast_pos.mpr hr
  have hden : ((s : ℚ) / r).den = r := Int.ofNat.inj <| by
    simpa using Rat.den_div_eq_of_coprime (a := s) (b := r) (by exact_mod_cast hr0) hcop
  have hnum : ((s : ℚ) / r).num = s := by
    simpa using Rat.num_div_eq_of_coprime (a := s) (b := r) (by exact_mod_cast hr0) hcop
  set u := s * ℓ % r
  set x : ℚ := θ₂ - u / r
  have hcast : ((x : ℚ) : ℝ) = (θ₂ : ℝ) - (u : ℕ) / r := by simp [x]
  rw [← hcast, UnitAddCircle.norm_eq, Rat.round_cast] at hθ
  have hxr : |(x - round x) * r| < 1 / 2 := by
    rw [abs_mul, abs_of_pos hr0, ← Rat.cast_lt (K := ℝ)]
    cast_nlinarith [abs_nonneg ((x : ℝ) - round x)]
  -- `round (θ₂ r) = u + round x · r`
  have hround : round (θ₂ * r) = u + round x * r := by
    have hdiff : θ₂ * r = (u + round x * r : ℤ) + (x - round x) * r := by
      push_cast [x]
      field_simp
      ring
    rw [round_eq_iff, hdiff]
    exact ⟨by linarith [(abs_lt.mp hxr).1], by linarith [(abs_lt.mp hxr).2]⟩
  have hu : (round (θ₂ * r) % (r : ℤ)).toNat = u := by
    rw [hround, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity)
      (by exact_mod_cast Nat.mod_lt _ hr), Int.toNat_natCast]
  rw [logOfFraction, hden, hnum, Int.toNat_natCast, hu]
  exact (calc u * BinaryGcd.modInv s r
      ≡ s * ℓ * BinaryGcd.modInv s r [MOD r] := (Nat.mod_modEq _ _).mul_right _
    _ = ℓ * (s * BinaryGcd.modInv s r) := by ring
    _ ≡ ℓ * 1 [MOD r] := (BinaryGcd.mul_modInv_modEq_one hr hcop).mul_left _
    _ = ℓ := mul_one ℓ)

/-- If the least discrete logarithm `ℓ % orderOf (g : ZMod N)` appears in `cands`, then
`selectLeastLog` returns it exactly. -/
theorem selectLeastLog_eq_mod_orderOf {N g h ℓ : ℕ}
    (hr : 0 < orderOf (g : ZMod N)) (hh : (h : ZMod N) = (g : ZMod N) ^ ℓ) {cands : List ℕ}
    (hmem : ℓ % orderOf (g : ZMod N) ∈ cands) :
    selectLeastLog N g h cands = ℓ % orderOf (g : ZMod N) := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hg : g ^ orderOf (g : ZMod 0) = 1 := by exact_mod_cast pow_orderOf_eq_one (g : ZMod 0)
    obtain rfl : g = 1 := (Nat.pow_eq_one.mp hg).resolve_right hr.ne'
    have hh1 : h = 1 := by simpa using hh
    subst hh1
    rw [Nat.cast_one, orderOf_one, Nat.mod_one] at hmem ⊢
    have hmin : (cands.filter (isLog 0 1 1)).min? = some 0 :=
      List.min?_eq_some_iff.mpr ⟨List.mem_filter.mpr ⟨hmem, rfl⟩, fun _ _ => Nat.zero_le _⟩
    rw [selectLeastLog, hmin, Option.getD_some]
  · set r := orderOf (g : ZMod N)
    have hfin : IsOfFinOrder (g : ZMod N) := orderOf_pos_iff.mp hr
    have hok : isLog N g h (ℓ % r) = true := by
      rw [isLog_iff hN, pow_mod_orderOf, hh]
    have hmin : (cands.filter (isLog N g h)).min? = some (ℓ % r) := by
      rw [List.min?_eq_some_iff]
      refine ⟨List.mem_filter.mpr ⟨hmem, hok⟩, fun c hc => ?_⟩
      have hpow : (g : ZMod N) ^ c = (g : ZMod N) ^ ℓ :=
        ((isLog_iff hN).mp (List.mem_filter.mp hc).2).trans hh
      exact (hfin.pow_eq_pow_iff_modEq.mp hpow) ▸ Nat.mod_le c r
    rw [selectLeastLog, hmin, Option.getD_some]

/-- The post-processing recovers the exact least discrete logarithm for `N > 1` and `s < r`. -/
private theorem dlogCandidate_eq_mod_orderOf_of_lt {N g h r s ℓ : ℕ} (hN : 1 < N)
    (hr : orderOf (g : ZMod N) = r) (hh : (h : ZMod N) = (g : ZMod N) ^ ℓ) (hs : s < r)
    (hcop : Nat.Coprime s r) {θ₁ θ₂ : ℚ}
    (h₁ : ‖(θ₁ : ℝ) - s / r‖ₒ ≤ 1 / 2 ^ (2 * Nat.clog 2 N))
    (h₂ : ‖(θ₂ : ℝ) - (s * ℓ % r : ℕ) / r‖ₒ ≤ 1 / 2 ^ (2 * Nat.clog 2 N)) :
    dlogCandidate N g h θ₁ θ₂ = ℓ % r := by
  have : NeZero N := ⟨by omega⟩
  have hrN : r < N := by
    have h1 := orderOf_le_card_univ
      (x := (orderOf_pos_iff.mp (by omega : 0 < orderOf (g : ZMod N))).isUnit.unit)
    rw [← orderOf_units, IsUnit.unit_spec, hr, ZMod.card_units_eq_totient] at h1
    exact h1.trans_lt (Nat.totient_lt N hN)
  obtain ⟨d, hd, hrec⟩ := exists_recoverDyadic_phaseCell hrN.le hs h₁
  have hδ : (r : ℝ) * (1 / 2 ^ (2 * Nat.clog 2 N)) < 1 / 2 := by
    have hscale : N ^ 2 ≤ 2 ^ (2 * Nat.clog 2 N) :=
      (Nat.pow_le_pow_left (Nat.le_pow_clog one_lt_two N) 2).trans_eq (by rw [← pow_mul, mul_comm])
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    cast_nlinarith
  rw [dlogCandidate, selectLeastLog_eq_mod_orderOf (by omega) hh ?_, hr]
  rw [hr, ← logOfFraction_eq_mod (by omega) hcop h₂ hδ]
  rcases hd with rfl | rfl | rfl <;> simp [cellLog, hrec]

/-- The candidate of a cell is at most `N - 1`. -/
private theorem cellLog_le (N : ℕ) (θ₂ : ℚ) (c : ℕ) : cellLog N θ₂ c ≤ N - 1 := by
  unfold cellLog
  cases hq : recoverDyadic N c with
  | none => exact Nat.zero_le _
  | some q =>
    have : logOfFraction θ₂ q < N := (Nat.mod_lt _ q.den_pos).trans_le (recoverDyadic_mem_cell hq).1
    simp only [Option.map_some, Option.getD_some]
    omega

/-- The output is at most `N - 1` (in particular `0` for `N ≤ 1`). -/
private theorem dlogCandidate_le (N g h : ℕ) (θ₁ θ₂ : ℚ) :
    dlogCandidate N g h θ₁ θ₂ ≤ N - 1 := by
  unfold dlogCandidate selectLeastLog
  cases hmin : (([cellLog N θ₂ (phaseCell N θ₁ 0),
      cellLog N θ₂ (phaseCell N θ₁ 1),
      cellLog N θ₂ (phaseCell N θ₁ (recoveryScale N - 1))].filter (isLog N g h)).min?) with
  | none => exact Nat.zero_le _
  | some m =>
    have hm := (List.mem_filter.mp (List.min?_eq_some_iff.mp hmin).1).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> exact cellLog_le N _ _

/-- **The output is below `N`**, so it fits in the bits of `N`. -/
theorem dlogCandidate_lt {N : ℕ} (hN : 0 < N) (g h : ℕ) (θ₁ θ₂ : ℚ) :
    dlogCandidate N g h θ₁ θ₂ < N := by
  have := dlogCandidate_le N g h θ₁ θ₂
  omega

/-- **Shor's post-processing recovers the exact least discrete logarithm.** Let `g` have order
`r > 0` modulo `N` and `h ≡ g ^ ℓ (mod N)`. If `θ₁` is within `2 ^ -(2 ⌈log₂ N⌉)` of `s / r` and
`θ₂` within `2 ^ -(2 ⌈log₂ N⌉)` of `(s ℓ mod r) / r` on the circle, for some `s` coprime to `r`,
then `dlogCandidate N g h θ₁ θ₂ = ℓ % r`. -/
theorem dlogCandidate_eq_mod_orderOf {N g h r s ℓ : ℕ} (hr : orderOf (g : ZMod N) = r)
    (hr0 : 0 < r) (hh : (h : ZMod N) = (g : ZMod N) ^ ℓ) (hcop : Nat.Coprime s r) {θ₁ θ₂ : ℚ}
    (h₁ : ‖(θ₁ : ℝ) - s / r‖ₒ ≤ 1 / 2 ^ (2 * Nat.clog 2 N))
    (h₂ : ‖(θ₂ : ℝ) - (s * ℓ % r : ℕ) / r‖ₒ ≤ 1 / 2 ^ (2 * Nat.clog 2 N)) :
    dlogCandidate N g h θ₁ θ₂ = ℓ % r := by
  rcases lt_or_ge 1 N with hN | hN
  · -- replace `s` by `s mod r`, which changes neither hypothesis
    refine dlogCandidate_eq_mod_orderOf_of_lt (s := s % r) hN hr hh (Nat.mod_lt _ hr0)
      (by rwa [Nat.Coprime, ← Nat.gcd_rec r s, Nat.gcd_comm]) ?_ (by rwa [Nat.mod_mul_mod])
    have hs : (θ₁ : ℝ) - (s % r : ℕ) / r = (θ₁ : ℝ) - s / r + (s / r : ℕ) := by
      field_simp
      cast_linarith [Nat.mod_add_div s r]
    rwa [hs, UnitAddCircle.norm_eq, round_add_natCast, Int.cast_add, Int.cast_natCast,
      add_sub_add_right_eq_sub, ← UnitAddCircle.norm_eq]
  · have hle := dlogCandidate_le N g h θ₁ θ₂
    have hr1 : r = 1 := by
      obtain rfl | rfl : N = 0 ∨ N = 1 := by omega
      · have hg : g ^ r = 1 := by exact_mod_cast hr ▸ pow_orderOf_eq_one (g : ZMod 0)
        rw [← hr, (Nat.pow_eq_one.mp hg).resolve_right hr0.ne', Nat.cast_one, orderOf_one]
      · rw [← hr, Subsingleton.elim (g : ZMod 1) 1, orderOf_one]
    rw [hr1, Nat.mod_one]
    omega

/-! ### Polynomial time -/

private theorem logOfFraction_polyTime :
    ComputableInPolyTime (fun p : ℚ × ℚ => logOfFraction p.1 p.2) (encProd encRat encRat)
      encNat := by
  have hmi := @ComputableInPolyTime.binary_modInv'
  unfold logOfFraction
  polytime

private theorem cellLog_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℚ) × ℕ => cellLog p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encRat) encNat) encNat := by
  have hrec := recoverDyadic_polyTime
  have hlog := logOfFraction_polyTime
  unfold cellLog
  polytime

/-- The check `g ^ ℓ ≡ h (mod N)` is polynomial-time, from `N`, `g`, `h` and `ℓ` in binary. -/
@[fun_prop]
theorem isLog_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℕ => isLog p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encNat (encProd encNat encNat)) encNat) encBool := by
  unfold isLog
  exact .beq (computableInPolyTime_powMod (by polytime) (by polytime) (by polytime))
    (.binary_mod' (by polytime) (by polytime))

/-- Selecting the smallest valid logarithm candidate is polynomial-time. -/
@[fun_prop]
theorem selectLeastLog_polyTime {α : Type} {input : α ↪ List Bool}
    {N g h : α → ℕ} {cands : α → List ℕ}
    (hN : ComputableInPolyTime N input encNat)
    (hg : ComputableInPolyTime g input encNat)
    (hh : ComputableInPolyTime h input encNat)
    (hc : ComputableInPolyTime cands input (encList encNat)) :
    ComputableInPolyTime (fun a => selectLeastLog (N a) (g a) (h a) (cands a)) input encNat :=
  .binary_min?_getD 0
    (.filterWith (par := fun a => (N a, g a, h a)) isLog_polyTime (by polytime) hc)

/-- **The post-processing is polynomial-time**, from `N`, `g` and `h` in binary and the two phase
estimates as binary rationals. -/
@[fun_prop]
theorem dlogCandidate_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ) × ℚ × ℚ =>
        dlogCandidate p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encProd (encProd encNat (encProd encNat encNat)) (encProd encRat encRat)) encNat := by
  have _ := cellLog_polyTime
  have _ := phaseCell_polyTime
  have _ := recoveryScale_polyTime
  exact selectLeastLog_polyTime (by polytime) (by polytime) (by polytime) (by polytime)

end Cslib.Quantum
