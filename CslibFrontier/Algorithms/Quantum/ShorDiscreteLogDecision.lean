/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Algorithms.Quantum.DLogRecovery
import CslibFrontier.Algorithms.Quantum.ShorDiscreteLog
import CslibFrontier.Computability.Complexity.Classes.BQP.AdaptiveSearch
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd

/-!
# Discrete logarithm as a decision problem is in `BQP`

**Discrete logarithm as a decision problem** (`Cslib.Complexity.DISCRETE_LOG`) asks, for
binary-encoded `(N, g, h, k)`, whether `1 < N`, `Nat.Coprime g N`, and
`∃ ℓ ≤ k, (g : ZMod N) ^ ℓ = h`. It is in `BQP` (`Cslib.Complexity.DISCRETE_LOG_mem_BQP`): a
single query (`T = 1`, `δ = 1 / 3`) via `Cslib.Complexity.mem_BQP_of_adaptiveSearch` to Shor's
least-discrete-logarithm circuit family
(`Cslib.Quantum.exists_uniformCircuitFamily_leastDiscreteLog` in
`CslibFrontier/Algorithms/Quantum/ShorDiscreteLog.lean`), followed by classical checks for
`1 < N`, `Nat.gcd g N = 1`, `g ^ ℓ' ≡ h (mod N)`, and `ℓ' ≤ k`, decides `DISCRETE_LOG` with
bounded error `2 / 3`.

**Scope.** Completes the discrete-logarithm part of the Shor plan (issue 20506): the `BQP`
decision version of discrete logarithm, over the binary encoding of quadruples `(N, g, h, k)`.

**Deviations from [Shor][Shor1997].** Shor computes discrete logarithms modulo a prime `p` to a
generator `g` as a search problem; the bounded-exponent decision version `DISCRETE_LOG` is the
standard `BQP` decision corollary. Here `N` is any modulus `> 1`, `g` any unit modulo `N`, and `h`
any residue; Kitaev's phase estimation ([Kitaev, Shen, Vyalyi][KitaevShenVyalyi2002], §13.5) with
the phase gate `S` compiled exactly by Aharonov's real encoding replaces Shor's quantum Fourier
transform `A_q`. The polynomial size bound is existential, and classical post-processing runs
inside the circuit.

## Main definitions

* `Cslib.Complexity.DiscreteLogBoundInstance`, `Cslib.Complexity.encDiscreteLogBoundInstance`:
  instances `(N, g, h, k)` and their binary encoding.
* `Cslib.Complexity.DISCRETE_LOG`: the instances `(N, g, h, k)` with `1 < N`, `g` coprime to `N`,
  and `g ^ ℓ ≡ h (mod N)` for some `ℓ ≤ k`.

## Main results

* `Cslib.Complexity.DISCRETE_LOG_mem_BQP`: discrete logarithm as a decision problem is in `BQP`.

## References

* [P. W. Shor, *Polynomial-time algorithms for prime factorization and discrete logarithms on a
  quantum computer*][Shor1997], §6 (arXiv:quant-ph/9508027v2, pp. 19–24)
* [Kitaev, Shen, Vyalyi, *Classical and Quantum Computation*][KitaevShenVyalyi2002], §13.5
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- An instance of discrete logarithm as a decision problem: modulus `N`, base `g`, target `h`,
and upper bound `k` on the exponent. -/
@[ext]
structure DiscreteLogBoundInstance where
  /-- The modulus. -/
  N : ℕ
  /-- The base. -/
  g : ℕ
  /-- The target residue. -/
  h : ℕ
  /-- The upper bound on the discrete logarithm. -/
  k : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- The binary encoding of discrete-logarithm decision instances: `N`, `g`, `h`, and `k` in
binary, least significant bit first and right-nested framed
(`encProd encNat (encProd encNat (encProd encNat encNat))`). -/
enc_structure encDiscreteLogBoundInstance : DiscreteLogBoundInstance where
  N : encNat,
  g : encNat,
  h : encNat,
  k : encNat

/-- **Discrete logarithm as a decision problem**: instances `(N, g, h, k)` with `1 < N`, `g`
coprime to `N`, and `g ^ ℓ ≡ h (mod N)` for some `ℓ ≤ k`. -/
@[expose] def DISCRETE_LOG : Set DiscreteLogBoundInstance :=
  {x | 1 < x.N ∧ Nat.Coprime x.g x.N ∧ ∃ ℓ ≤ x.k, (x.g : ZMod x.N) ^ ℓ = x.h}

attribute [nolint defsWithUnderscore] DISCRETE_LOG

/-! #### Non-vacuity and boundary witnesses -/

private example (x : DiscreteLogBoundInstance) :
    encDiscreteLogBoundInstance x =
      encProd encNat (encProd encNat (encProd encNat encNat)) (x.N, (x.g, (x.h, x.k))) :=
  rfl

private example : (⟨5, 2, 3, 3⟩ : DiscreteLogBoundInstance) ∈ DISCRETE_LOG :=
  ⟨by decide, by decide, 3, le_rfl, by decide⟩

private example : (⟨5, 2, 3, 2⟩ : DiscreteLogBoundInstance) ∉ DISCRETE_LOG := by
  rintro ⟨-, -, ℓ, hℓ, hpow⟩
  interval_cases ℓ <;> revert hpow <;> decide

private example : (⟨7, 2, 4, 3⟩ : DiscreteLogBoundInstance) ∈ DISCRETE_LOG :=
  ⟨by decide, by decide, 2, by decide, by decide⟩

private example : (⟨7, 2, 3, 10⟩ : DiscreteLogBoundInstance) ∉ DISCRETE_LOG := by
  rintro ⟨-, -, ℓ, hℓ, hpow⟩
  interval_cases ℓ <;> revert hpow <;> decide

private example : (⟨6, 2, 4, 2⟩ : DiscreteLogBoundInstance) ∉ DISCRETE_LOG := by
  rintro ⟨-, hcop, -⟩
  exact absurd hcop (by decide)

private example : (⟨0, 1, 1, 0⟩ : DiscreteLogBoundInstance) ∉ DISCRETE_LOG := by
  rintro ⟨hN, -⟩
  exact absurd hN (by decide)

private example : (⟨1, 0, 0, 0⟩ : DiscreteLogBoundInstance) ∉ DISCRETE_LOG := by
  rintro ⟨hN, -⟩
  exact absurd hN (by decide)

private example : (⟨5, 7, 9, 2⟩ : DiscreteLogBoundInstance) ∈ DISCRETE_LOG :=
  ⟨by decide, by decide, 2, le_rfl, by decide⟩

private example : (⟨5, 2, 1, 0⟩ : DiscreteLogBoundInstance) ∈ DISCRETE_LOG :=
  ⟨by decide, by decide, 0, le_rfl, by decide⟩

/-! #### Single-query reduction to `exists_uniformCircuitFamily_leastDiscreteLog` -/

open Quantum Cslib.BitString

/-- The query sent to the least-discrete-logarithm circuit: `N ‖ g ‖ h`, each in `w` bits where
`w = (encDiscreteLogBoundInstance a).length`. -/
private def dlogQuery (p : DiscreteLogBoundInstance × List (List Bool)) : List Bool :=
  let w := (encDiscreteLogBoundInstance p.1).length
  lowBits w p.1.N ++ lowBits w p.1.g ++ lowBits w p.1.h

/-- The classical decision from the single query answer `ys`: check `1 < N`, `gcd g N = 1`,
`g ^ ℓ' ≡ h (mod N)`, and `ℓ' ≤ k` for `ℓ' = lsbValue (ys.headD [])`. -/
private def dlogDecision (p : DiscreteLogBoundInstance × List (List Bool)) : Bool :=
  let ℓ := lsbValue (p.2.headD [])
  decide (1 < p.1.N) && decide (Nat.gcd p.1.g p.1.N = 1) &&
    isLog p.1.N p.1.g p.1.h ℓ && decide (ℓ ≤ p.1.k)

open Classical in
/-- The specification predicate for the least-discrete-logarithm search query: `q` unpacks to
`(N, g, h)` with `1 < N`, `g` coprime to `N`, and `y` encodes the least discrete logarithm
`ℓ' < orderOf (g : ZMod N)` with `g ^ ℓ' = h`. -/
private noncomputable def leastDLogOk (p : List Bool × List Bool) : Bool :=
  let w := p.1.length / 3
  let N := dlogPart (3 * w) 0 p.1
  let g := dlogPart (3 * w) 1 p.1
  let h := dlogPart (3 * w) 2 p.1
  let ℓ := lsbValue p.2
  decide (1 < N ∧ Nat.Coprime g N ∧ (g : ZMod N) ^ ℓ = h ∧ ℓ < orderOf (g : ZMod N))

/-- Each of `N`, `g`, and `h` fits strictly below `2 ^ (encDiscreteLogBoundInstance a).length`. -/
private theorem fields_lt_two_pow_encLength (a : DiscreteLogBoundInstance) :
    a.N < 2 ^ (encDiscreteLogBoundInstance a).length ∧
      a.g < 2 ^ (encDiscreteLogBoundInstance a).length ∧
      a.h < 2 ^ (encDiscreteLogBoundInstance a).length := by
  have bound {n : ℕ} (hle : (encNat n).length ≤ (encDiscreteLogBoundInstance a).length) :
      n < 2 ^ (encDiscreteLogBoundInstance a).length :=
    (Nat.lt_size_self n).trans_le <| Nat.pow_le_pow_right zero_lt_two <| by
      rwa [encNat_apply, Nat.size_eq_bits_len] at hle
  exact ⟨bound (encDiscreteLogBoundInstance_N_length_le a),
    bound (encDiscreteLogBoundInstance_g_length_le a),
    bound (encDiscreteLogBoundInstance_h_length_le a)⟩

/-- The query word has length `3 * (encDiscreteLogBoundInstance a).length`. -/
private theorem length_dlogQuery (a : DiscreteLogBoundInstance) (ys : List (List Bool)) :
    (dlogQuery (a, ys)).length = 3 * (encDiscreteLogBoundInstance a).length := by
  simp only [dlogQuery, List.length_append, length_lowBits]
  omega

/-- Constructing `dlogQuery` is computable in polynomial time. -/
private theorem dlogQuery_polyTime :
    ComputableInPolyTime dlogQuery
      (encProd encDiscreteLogBoundInstance (encList encBits)) encBits := by
  polytime [dlogQuery]

/-- Computing `dlogDecision` is computable in polynomial time. -/
private theorem dlogDecision_polyTime :
    ComputableInPolyTime dlogDecision
      (encProd encDiscreteLogBoundInstance (encList encBits)) encBool := by
  have _ := isLog_polyTime
  polytime [dlogDecision]

/-- Characterization of `leastDLogOk` on `dlogQuery (a, ys)`. -/
private theorem leastDLogOk_dlogQuery_iff (a : DiscreteLogBoundInstance) (ys : List (List Bool))
    (y : List Bool) :
    leastDLogOk (dlogQuery (a, ys), y) = true ↔
      1 < a.N ∧ Nat.Coprime a.g a.N ∧ (a.g : ZMod a.N) ^ lsbValue y = a.h ∧
        lsbValue y < orderOf (a.g : ZMod a.N) := by
  obtain ⟨hN, hg, hh⟩ := fields_lt_two_pow_encLength a
  obtain ⟨hpN, hpg, hph⟩ := dlogPart_input hN hg hh
  dsimp only [leastDLogOk]
  rw [decide_eq_true_eq, length_dlogQuery, Nat.mul_div_right _ (by decide), dlogQuery,
    hpN, hpg, hph]

/-- On any valid length-1 answer list for `leastDLogOk`, `dlogDecision` decides `DISCRETE_LOG`. -/
private theorem dlogDecision_eq_true_iff (a : DiscreteLogBoundInstance) (ys : List (List Bool))
    (hlen : ys.length = 1)
    (hv : AdaptiveSearch.Valid leastDLogOk (fun ys => dlogQuery (a, ys)) ys) :
    dlogDecision (a, ys) = true ↔ a ∈ DISCRETE_LOG := by
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hlen
  dsimp only [dlogDecision, List.headD_cons]
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2, lsbValue y, of_decide_eq_true h.2, (isLog_iff (by omega)).mp h.1.2⟩
  · rintro ⟨hN, hcop, ℓ, hℓk, hpow⟩
    have : NeZero a.N := ⟨by omega⟩
    have hr0 : 0 < orderOf (a.g : ZMod a.N) := by
      rw [← ZMod.coe_unitOfCoprime a.g hcop, orderOf_units]
      exact orderOf_pos _
    have hlt : ℓ % orderOf (a.g : ZMod a.N) < 2 ^ (encDiscreteLogBoundInstance a).length :=
      (Nat.mod_lt ℓ hr0).trans <|
        (orderOf_le_card_univ.trans (ZMod.card a.N).le).trans_lt (fields_lt_two_pow_encLength a).1
    have hok := hv 0 (by simp)
      ⟨lowBits (encDiscreteLogBoundInstance a).length (ℓ % orderOf (a.g : ZMod a.N)),
        (leastDLogOk_dlogQuery_iff a [] _).mpr <| by
          rw [lsbValue_lowBits hlt, pow_mod_orderOf, hpow]
          exact ⟨hN, hcop, rfl, Nat.mod_lt ℓ hr0⟩⟩
    obtain ⟨-, -, hpow', hlt'⟩ := (leastDLogOk_dlogQuery_iff a [] y).mp hok
    have hmod := (orderOf_pos_iff.mp hr0).pow_eq_pow_iff_modEq.mp (hpow'.trans hpow.symm)
    have hle : lsbValue y ≤ a.k :=
      calc lsbValue y = lsbValue y % orderOf (a.g : ZMod a.N) := (Nat.mod_eq_of_lt hlt').symm
        _ = ℓ % orderOf (a.g : ZMod a.N) := hmod
        _ ≤ ℓ := Nat.mod_le ℓ _
        _ ≤ a.k := hℓk
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hN, hcop⟩, (isLog_iff (by omega)).mpr hpow'⟩, decide_eq_true hle⟩

/-- A least-discrete-logarithm circuit family achieves `searchProb leastDLogOk ≥ 1 - 1 / 3` on
every satisfiable query `dlogQuery (a, ys)`. -/
private theorem two_thirds_le_searchProb_leastDLogOk {F : UniformCircuitFamily}
    (hF : ∀ (w N g h : ℕ), 1 < N → N < 2 ^ w → g < 2 ^ w → h < 2 ^ w →
      Nat.Coprime g N → (∃ ℓ : ℕ, (h : ZMod N) = (g : ZMod N) ^ ℓ) →
      2 / 3 ≤ measureProb (Circuit.run (Circuit.ofCodes (F.width (3 * w)) (F.gates (3 * w)))
          (inputState (F.width (3 * w)) (lowBits w N ++ lowBits w g ++ lowBits w h)))
        (Finset.univ.filter fun Y =>
          (g : ZMod N) ^
              Cslib.BitString.lsbValue (List.ofFn fun i : Fin (3 * w) => readBit Y i) = h ∧
          Cslib.BitString.lsbValue (List.ofFn fun i : Fin (3 * w) => readBit Y i) <
            orderOf (g : ZMod N)))
    (a : DiscreteLogBoundInstance) (ys : List (List Bool))
    (hs : ∃ y, leastDLogOk (dlogQuery (a, ys), y) = true) :
    1 - (1 / 3 : ℝ) ≤ F.searchProb leastDLogOk (dlogQuery (a, ys)) := by
  obtain ⟨y, hy⟩ := hs
  obtain ⟨hN, hcop, hpow, -⟩ := (leastDLogOk_dlogQuery_iff a ys y).mp hy
  obtain ⟨hNw, hgw, hhw⟩ := fields_lt_two_pow_encLength a
  set w := (encDiscreteLogBoundInstance a).length
  have h1 := hF w a.N a.g a.h hN hNw hgw hhw hcop ⟨lsbValue y, hpow.symm⟩
  rw [UniformCircuitFamily.searchProb]
  generalize hl : (dlogQuery (a, ys)).length = l
  obtain rfl : l = 3 * w := hl.symm.trans (length_dlogQuery a ys)
  refine (show (1 : ℝ) - 1 / 3 ≤ 2 / 3 by norm_num).trans (h1.trans_eq ?_)
  congr 1
  ext Y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, leastDLogOk_dlogQuery_iff]
  exact ⟨fun h => ⟨hN, hcop, h⟩, fun h => h.2.2⟩

/-- **Discrete logarithm as a decision problem is in `BQP`**: a polynomial-time uniform family of
quantum circuits over the Hadamard, NOT, CNOT and Toffoli gates decides with bounded error whether
there exists `ℓ ≤ k` with `g ^ ℓ ≡ h (mod N)`, for binary-encoded `(N, g, h, k)` with `1 < N` and
`g` coprime to `N`. -/
theorem DISCRETE_LOG_mem_BQP : DISCRETE_LOG ∈ BQP encDiscreteLogBoundInstance := by
  obtain ⟨F, hF⟩ := exists_uniformCircuitFamily_leastDiscreteLog
  exact mem_BQP_of_adaptiveSearch F (ok := leastDLogOk) (L := fun n => 3 * n) (T := fun _ => 1)
    (by polytime) (by polytime) dlogQuery_polyTime length_dlogQuery dlogDecision_polyTime
    (δ := fun _ => 1 / 3) (fun _ => by norm_num) (two_thirds_le_searchProb_leastDLogOk hF)
    fun a ys hlen _ hv => dlogDecision_eq_true_iff a ys hlen hv

end Cslib.Complexity
