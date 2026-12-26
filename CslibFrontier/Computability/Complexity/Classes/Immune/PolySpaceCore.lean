/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
public import CslibFrontier.Computability.Complexity.Classes.Immune.PolyTimeCore
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Computability.Complexity.Problems.TQBF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Complexity.Classes.EXPSPACE.Decidable
import CslibFrontier.Computability.Complexity.Classes.EXPSPACE.Padding
import CslibFrontier.Computability.Complexity.Classes.EXPSPACE.Separation
import CslibFrontier.Computability.Complexity.Classes.Immune.DelayedDiagonal
import CslibFrontier.Computability.Complexity.Classes.Ladner.Stages
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Complexity.Classes.Space.Closure
import CslibFrontier.Computability.Complexity.Classes.Space.Countable
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Composition.SmallSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Splice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolySpace
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-space complexity cores

This module is an independent native extension of the complexity-core theory of `Immune.Core`,
`Immune.PolyTimeCore`, and `Immune.RecursiveCore` from polynomial time (`P`) to polynomial space
(`PSPACE`) in the library's binary `MultiTapeTM` / arbitrary-encoding model. No primary-source
theorem or page correspondence is claimed; the references below provide background literature.

A set `X` is a **polynomial-space complexity core** of `A` (`Cslib.Complexity.IsPolySpaceCore`)
when every multi-tape Turing machine with binary alphabet and finitely many states deciding `A`
uses more than `s |enc x|` work-tape cells on all but finitely many `x ∈ X`, for every
polynomially bounded `s`. For decidable problems, these coincide with the class-level complexity
cores for `PSPACE` (`Cslib.Complexity.isPolySpaceCore_iff_isComplexityCore`):

* From `IsComplexityCore (PSPACE enc) A X` to `IsPolySpaceCore enc A X`: on any input where a
  decider `tm` stays within space `s |enc x|`, configuration counting bounds its halting time by
  `2 ^ poly(|enc x|)` and `Universal.cfgSpace_desc_le` bounds its simulated configuration size by
  `poly(|enc x|)`. Simulating `tm` via `Universal.budgetedUniversal` therefore puts the
  bounded-space halting instances for each answer bit inside a `PSPACE` subset of `A` or of its
  complement.
* From `IsPolySpaceCore enc A X` to `IsComplexityCore (PSPACE enc) A X`: for `B ∈ PSPACE enc`
  contained in `A` or in its complement, deciding `B` first and answering the constant bit on `B`
  yields a decider of `A` running in polynomial space on `B`.

Because `PSPACE enc` is countable (`Cslib.Complexity.countable_PSPACE`), contains all finite sets,
and is closed under union and complement, every problem outside `PSPACE enc` has an infinite proper
`PSPACE`-complexity core (`Cslib.Complexity.notMem_PSPACE_iff_exists_infinite_isPolySpaceCore`).
For any decidable problem `A` on bit strings outside `PSPACE`, instantiating
`Cslib.Complexity.DelayedDiagonal` (`Immune.DelayedDiagonal`) over space-budgeted universal
simulations constructs an `EXPSPACE` **selector** `Cslib.Complexity.RecursiveSpaceCore.selected d`
(`Cslib.Complexity.RecursiveSpaceCore.selected_mem_EXPSPACE`), whose intersection
`core d A = A ∩ selected d` yields an infinite **decidable** proper `PSPACE`-complexity core
(`Cslib.Complexity.RecursiveSpaceCore.isDecidable_core`,
`Cslib.Complexity.exists_infinite_isDecidable_isPolySpaceCore`), instantiated unconditionally by
`PSPACE ⊊ EXPSPACE`
(`Cslib.Complexity.exists_mem_EXPSPACE_infinite_isDecidable_isPolySpaceCore`).

## Main definitions

* `Cslib.Complexity.IsPolySpaceCore`: machine-level polynomial-space complexity core.
* `Cslib.Complexity.RecursiveSpaceCore.requirement`,
  `Cslib.Complexity.RecursiveSpaceCore.selected`, `Cslib.Complexity.RecursiveSpaceCore.core`:
  space-budgeted `PSPACE` requirements, the `EXPSPACE` delayed-diagonalization selector, and the
  resulting decidable proper core `A ∩ selected d`.

## Main results

* `Cslib.Complexity.isPolySpaceCore_iff_isComplexityCore`: equivalence of machine-level
  polynomial-space cores and `PSPACE` complexity cores for decidable problems.
* `Cslib.Complexity.notMem_PSPACE_iff_exists_infinite_isPolySpaceCore`: a problem lies outside
  `PSPACE` iff it has an infinite proper polynomial-space complexity core.
* `Cslib.Complexity.exists_infinite_isDecidable_isPolySpaceCore`,
  `Cslib.Complexity.notMem_PSPACE_iff_exists_infinite_isDecidable_isPolySpaceCore`: decidable
  proper `PSPACE`-complexity cores for decidable bit-string problems outside `PSPACE`.
* `Cslib.Complexity.exists_mem_EXPSPACE_infinite_isDecidable_isPolySpaceCore`,
  `Cslib.Complexity.PolyTimeHard.exists_infinite_isPolySpaceCore_EXPSPACE`: unconditional
  `PSPACE`-complexity cores from `PSPACE ⊊ EXPSPACE`.
* `Cslib.Complexity.PSPACEHard.exists_infinite_isPolyTimeCore_of_P_ne_PSPACE`,
  `Cslib.Complexity.TQBF.exists_infinite_isPolyTimeCore_of_P_ne_PSPACE`: polynomial-time cores
  for `PSPACE`-hard problems (and `TQBF`) assuming `P ≠ PSPACE`.

## References

* [N. Lynch, *On reducibility to complex or sparse sets*][Lynch1975]
* [P. Orponen, U. Schöning, *The density and complexity of polynomial cores for intractable
  sets*][OrponenSchoening1986]
-/

public section

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

namespace Cslib.Complexity

/-! ### Polynomial-space universal simulation helpers -/

/-- Soundness of `budgetedUniversal` on the description of a total binary decider `tm`:
if the budgeted simulation halts with single output bit `r`, then `r = indicator A a`. -/
private theorem indicator_eq_of_budgetedUniversal {β : Type} {enc : β ↪ List Bool} {A : Set β}
    {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State)
    (htm : ∀ a, tm.Computes (enc a) [indicator A a]) {a : β} {t b : ℕ} {r : Bool}
    (heq : budgetedUniversal (desc eS eBit tm, (enc a).map eBit, t, b) = ([eBit r], true)) :
    indicator A a = r := by
  obtain ⟨j, -, hiter, -⟩ := budgetStep_iterate (desc eS eBit tm) ((enc a).map eBit) b t
  simp only [budgetedUniversal, hiter, Prod.mk.injEq] at heq
  have hsim := simulate_desc eS eBit tm (enc a) j
  have hst : (tm.runFrom (tm.initCfg (enc a)) j).Halted := by
    rw [Cfg.Halted, ← Option.isNone_iff_eq_none]
    have h2 := congrArg Prod.snd hsim
    simp only [simulate, run] at h2 heq
    exact h2.symm.trans heq.2
  have hout : ((stepOut (desc eS eBit tm) ((enc a).map eBit))^[j] (init (desc eS eBit tm), [])).2 =
      [eBit (indicator A a)] := by
    have h1 := congrArg Prod.fst hsim
    simp only [simulate] at h1
    rw [h1, (htm a).output_eq_of_halted hst]
    rfl
  rw [hout] at heq
  exact eBit.injective (List.singleton_injective heq.1)

/-- For a finite binary machine `tm` and space polynomial `c * (n + 1) ^ d`, there is a single
polynomial budget `B(n) = K * (n + 1) ^ (d + 1) + K` such that `2 ^ B(n)` dominates the
configuration-counting halting bound and `B(n)` dominates `cfgSpace` for every step count `T`. -/
private theorem exists_budget_poly_bound {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) (c d : ℕ) :
    ∃ K : ℕ, ∀ (w : List Bool) (s : ℕ), s ≤ c * (w.length + 1) ^ d →
      (w.length + 2) * storageBound Bool State k s ≤ 2 ^ (K * (w.length + 1) ^ (d + 1) + K) ∧
      (tm.RunsInSpace w s → ∀ T : ℕ,
        cfgSpace (desc eS eBit tm) (w.map eBit) T ≤ K * (w.length + 1) ^ (d + 1) + K) := by
  let D := descLen (desc eS eBit tm)
  let base := storageBoundBase Bool State k
  let e := storageBoundExp Bool k
  let K := (12 * D + 40) * (c + 3) + base + e * c + 4
  refine ⟨K, fun w s hs => ?_⟩
  have hp1 : w.length + 1 ≤ (w.length + 1) ^ (d + 1) := Nat.le_self_pow (Nat.succ_ne_zero d) _
  have hpd : (w.length + 1) ^ d ≤ (w.length + 1) ^ (d + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ d)
  have hs' : s ≤ c * (w.length + 1) ^ (d + 1) := hs.trans (Nat.mul_le_mul_left c hpd)
  refine ⟨?_, fun hrs T => ?_⟩
  · have h1 : w.length + 2 ≤ 2 ^ (w.length + 2) := Nat.lt_two_pow_self.le
    have h2 : base ≤ 2 ^ base := Nat.lt_two_pow_self.le
    have hpow : w.length + 2 + base + e * s ≤ K * (w.length + 1) ^ (d + 1) + K := by
      have hes : e * s ≤ e * c * (w.length + 1) ^ (d + 1) := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left e hs'
      have hK : e * c + 2 ≤ K := by omega
      have hK2 : base + 2 ≤ K := by omega
      have hmul := Nat.mul_le_mul_right ((w.length + 1) ^ (d + 1)) hK
      have := Nat.one_le_pow (d + 1) (w.length + 1) (Nat.succ_pos _)
      nlinarith
    calc (w.length + 2) * storageBound Bool State k s
        ≤ 2 ^ (w.length + 2) * (base * 2 ^ (e * s)) :=
          Nat.mul_le_mul h1 (storageBound_le_base_mul_pow s)
      _ ≤ 2 ^ (w.length + 2) * (2 ^ base * 2 ^ (e * s)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ = 2 ^ (w.length + 2 + base + e * s) := by rw [pow_add, pow_add]; ring
      _ ≤ 2 ^ (K * (w.length + 1) ^ (d + 1) + K) := Nat.pow_le_pow_right (by norm_num) hpow
  · have hcfg := cfgSpace_desc_le eS tm w hrs T
    have hlen : (encNat (w.length + 1)).length ≤ w.length + 1 := length_encNat_le_self _
    have hsum : s + (encNat (w.length + 1)).length + 1 ≤
        (c + 2) * (w.length + 1) ^ (d + 1) + 1 := by
      nlinarith
    have hK : (12 * D + 40) * (c + 2) ≤ K := by dsimp only [K]; nlinarith
    have hK2 : 12 * D + 40 ≤ K := by dsimp only [K]; nlinarith
    calc cfgSpace (desc eS eBit tm) (w.map eBit) T
        ≤ (12 * D + 40) * ((c + 2) * (w.length + 1) ^ (d + 1) + 1) :=
          hcfg.trans (Nat.mul_le_mul_left _ hsum)
      _ = (12 * D + 40) * (c + 2) * (w.length + 1) ^ (d + 1) + (12 * D + 40) := by ring
      _ ≤ K * (w.length + 1) ^ (d + 1) + K :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hK) hK2

/-- Testing whether `budgetedUniversal` on polynomial-time description, word, and unary-budget
inputs halts within `2 ^ b` steps and configuration budget `b` with singleton output `[eBit r]`
is computable in polynomial space. -/
private theorem computableInPolySpace_budgetedUniversal_eq_singleton {α : Type}
    {encIn : α ↪ List Bool} {d : α → Desc} {w : α → List Bool} {b : α → ℕ}
    (hd : ComputableInPolyTime d encIn eDesc) (hw : ComputableInPolyTime w encIn encBits)
    (hb : ComputableInPolyTime b encIn encUnary) (r : Bool) :
    ComputableInPolySpace
      (fun a => decide (budgetedUniversal (d a, (w a).map eBit, 2 ^ b a, b a) =
        ([eBit r], true)))
      encIn encBool := by
  have hpow : ComputableInPolyTime (fun a => 2 ^ b a) encIn encNat :=
    ComputableInPolyTime.binary_two_pow.comp hb
  have hin : ComputableInPolyTime
      (fun a => (d a, (w a).map eBit, 2 ^ b a, b a)) encIn eInS := by
    unfold eInS
    fun_prop
  have hsim : ComputableInPolySpace
      (fun a => budgetedUniversal (d a, (w a).map eBit, 2 ^ b a, b a)) encIn eOut :=
    computableInPolySpace_budgetedUniversal.comp (.of_polyTime hin)
  have hdec : ComputableInPolyTime (fun p : List ℕ × Bool => decide (p = ([eBit r], true)))
      eOut encBool := by unfold eOut; fun_prop
  exact (ComputableInPolySpace.of_polyTime hdec).comp hsim

/-- Completeness of `budgetedUniversal` on a binary decider `tm` computing `[r]`: if the step
clock `t` dominates the configuration-counting halting bound and `b` dominates `cfgSpace` at step
`t`, then `budgetedUniversal` halts with single output bit `r`. -/
private theorem budgetedUniversal_desc_eq_singleton {k : ℕ} {State : Type} [Fintype State]
    (eS : State ↪ ℕ) (tm : MultiTapeTM k Bool State) {w : List Bool} {r : Bool} {u s t b : ℕ}
    (hcts : tm.ComputesInTimeAndSpace w [r] u s)
    (htime : (w.length + 2) * storageBound Bool State k s ≤ t)
    (hcfg : cfgSpace (desc eS eBit tm) (w.map eBit) t ≤ b) :
    budgetedUniversal (desc eS eBit tm, w.map eBit, t, b) = ([eBit r], true) := by
  obtain ⟨hhalt, hout⟩ := hcts.of_card.runFrom_of_le htime
  simp only [budgetedUniversal_desc eS eBit tm w t b hcfg, hout, List.map_singleton,
    List.take_succ_cons, List.take_nil, hhalt, Option.isNone_none]

/-! ### Machine-level polynomial-space complexity cores -/

section PolySpaceCore

variable {β : Type} {enc : β ↪ List Bool} {A X : Set β}

/-- `X` is a **polynomial-space complexity core** of `A`: for every machine with a binary alphabet
and finitely many states deciding `A`, and every polynomially bounded `s`, the machine stays within
`s (enc x).length` work-tape cells on only finitely many `x ∈ X`. -/
def IsPolySpaceCore (enc : β ↪ List Bool) (A X : Set β) : Prop :=
  ∀ (k : ℕ) (State : Type) [Finite State] (tm : MultiTapeTM k Bool State),
    (∀ a, tm.Computes (enc a) [indicator A a]) → ∀ s : ℕ → ℕ, PolynomiallyBounded s →
      {x ∈ X | tm.RunsInSpace (enc x) (s (enc x).length)}.Finite

theorem isPolySpaceCore_iff : IsPolySpaceCore enc A X ↔
    ∀ (k : ℕ) (State : Type) [Finite State] (tm : MultiTapeTM k Bool State),
      (∀ a, tm.Computes (enc a) [indicator A a]) → ∀ s : ℕ → ℕ, PolynomiallyBounded s →
        {x ∈ X | tm.RunsInSpace (enc x) (s (enc x).length)}.Finite :=
  Iff.rfl

/-- **Complexity cores for `PSPACE` are polynomial-space complexity cores**: the instances on which
a decider stays within a polynomial space bound lie in a same-answer problem in `PSPACE`, by
space-budgeted universal simulation with a configuration-counting clock. -/
theorem IsComplexityCore.isPolySpaceCore (h : IsComplexityCore (PSPACE enc) A X) :
    IsPolySpaceCore enc A X := by
  classical
  intro k State _ tm htm s hs
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp hs
  obtain ⟨K, hK⟩ := exists_budget_poly_bound eS tm c d
  let bud : β → ℕ := fun a => K * ((enc a).length + 1) ^ (d + 1) + K
  let B : Bool → Set β := fun b =>
    {a | budgetedUniversal (desc eS eBit tm, (enc a).map eBit, 2 ^ bud a, bud a) =
      ([eBit b], true)}
  have hBPS (b : Bool) : B b ∈ PSPACE enc := by
    have he : ComputableInPolyTime (fun a : β => enc a) enc encBits := .of_eq fun _ => rfl
    have hbud : ComputableInPolyTime bud enc encUnary := by unfold bud; fun_prop
    exact ⟨_, computableInPolySpace_budgetedUniversal_eq_singleton
      (.const (desc eS eBit tm)) he hbud b, fun a => by simp [B]⟩
  have hfin (b : Bool) : (B b ∩ X).Finite :=
    isComplexityCore_iff.mp h _ (hBPS b) <| by
      cases b
      · exact .inr fun a ha => by
          simpa [indicator] using indicator_eq_of_budgetedUniversal eS tm htm ha
      · exact .inl fun a ha => by
          simpa [indicator] using indicator_eq_of_budgetedUniversal eS tm htm ha
  refine ((hfin false).union (hfin true)).subset fun x ⟨hxX, hxs⟩ => ?_
  obtain ⟨u, hu, hout⟩ := htm x
  have hcts : tm.ComputesInTimeAndSpace (enc x) [indicator A x] u (s (enc x).length) :=
    ⟨⟨u, hu, hout⟩, runsInTime_of_halted hu, hxs⟩
  obtain ⟨htime, hcfg⟩ := hK (enc x) (s (enc x).length) (hcd (enc x).length)
  have hmem : x ∈ B (indicator A x) :=
    budgetedUniversal_desc_eq_singleton eS tm hcts htime (hcfg hxs _)
  cases hb : indicator A x
  · exact .inl ⟨hb ▸ hmem, hxX⟩
  · exact .inr ⟨hb ▸ hmem, hxX⟩

/-- A problem in `PSPACE` on which the decidable problem `A` is constant, with value `b`, meets
every polynomial-space complexity core of `A` in a finite set. -/
private theorem IsPolySpaceCore.finite_inter_of_indicator_eq {B : Set β}
    (h : IsPolySpaceCore enc A X) (hA : IsDecidable A enc) (hB : B ∈ PSPACE enc) {b : Bool}
    (hBA : ∀ x ∈ B, indicator A x = b) : (B ∩ X).Finite := by
  obtain ⟨c, Tc, Sc, hcO, hSc, hcB⟩ := mem_PSPACE_iff_computableInO.mp hB
  obtain ⟨k, k', State, _, tm, htm, hBts⟩ := exists_decider_ite_of_indicator_eq hA hcO hcB hBA
  obtain ⟨c₁, d₁, hcd⟩ := hSc.exists_le
  have hs : PolynomiallyBounded fun n => k * (c₁ * (n + 1) ^ d₁ + n + 1) := by fun_prop
  refine (h k' State tm htm _ hs).subset fun x ⟨hxB, hxX⟩ =>
    ⟨hxX, (hBts x hxB).2.2.mono ?_⟩
  have := hcd x
  exact Nat.mul_le_mul_left k (by omega)

/-- **Polynomial-space complexity cores of decidable problems are complexity cores for `PSPACE`.**
-/
theorem IsPolySpaceCore.isComplexityCore (h : IsPolySpaceCore enc A X) (hA : IsDecidable A enc) :
    IsComplexityCore (PSPACE enc) A X := by
  classical
  refine isComplexityCore_iff.mpr fun B hB hBA => ?_
  rcases hBA with hBA | hBA
  · exact h.finite_inter_of_indicator_eq hA hB (b := true) fun x hx => by
      simp [indicator, hBA hx]
  · exact h.finite_inter_of_indicator_eq hA hB (b := false) fun x hx => by
      simp [indicator, show x ∉ A from hBA hx]

/-- **For decidable problems, polynomial-space complexity cores are the complexity cores for
`PSPACE`.** -/
theorem isPolySpaceCore_iff_isComplexityCore (hA : IsDecidable A enc) :
    IsPolySpaceCore enc A X ↔ IsComplexityCore (PSPACE enc) A X :=
  ⟨fun h => h.isComplexityCore hA, IsComplexityCore.isPolySpaceCore⟩

/-- A problem in `PSPACE` has only finite polynomial-space complexity cores. -/
theorem IsPolySpaceCore.finite_of_mem_PSPACE (h : IsPolySpaceCore enc A X)
    (hA : A ∈ PSPACE enc) : X.Finite :=
  (h.isComplexityCore (isDecidable_of_mem_PSPACE hA)).finite_of_mem hA (compl_mem_PSPACE hA)

/-- Every polynomial-space complexity core is a polynomial-time complexity core, since `P ⊆ PSPACE`.
-/
theorem IsPolySpaceCore.isPolyTimeCore (h : IsPolySpaceCore enc A X) :
    IsPolyTimeCore enc A X := by
  refine isPolyTimeCore_iff.mpr fun k State _ tm htm p hp => ?_
  have hdec : IsDecidable A enc :=
    isDecidable_iff_isComputable_indicator.mpr (isComputable_iff.mpr ⟨k, State, ‹_›, tm, htm⟩)
  exact isPolyTimeCore_iff.mp
    ((h.isComplexityCore hdec).mono P_subset_PSPACE).isPolyTimeCore k State tm htm p hp

/-- **A problem is outside `PSPACE` exactly when it has an infinite core for `PSPACE`.** -/
theorem notMem_PSPACE_iff_exists_infinite_isComplexityCore :
    A ∉ PSPACE enc ↔ ∃ X ⊆ A, X.Infinite ∧ IsComplexityCore (PSPACE enc) A X :=
  ⟨fun hA => exists_infinite_isComplexityCore_subset (countable_PSPACE enc)
      (fun _ hF => P_subset_PSPACE hF.mem_P) (fun _ hB _ hB' => union_mem_PSPACE hB hB') hA,
    fun ⟨_, _, hX, h⟩ hA => hX (h.finite_of_mem hA (compl_mem_PSPACE hA))⟩

/-- **A problem is outside `PSPACE` exactly when it has an infinite polynomial-space complexity
core inside it.** -/
theorem notMem_PSPACE_iff_exists_infinite_isPolySpaceCore :
    A ∉ PSPACE enc ↔ ∃ X ⊆ A, X.Infinite ∧ IsPolySpaceCore enc A X := by
  refine ⟨fun hA => ?_, fun ⟨_, _, hX, h⟩ hA => hX (h.finite_of_mem_PSPACE hA)⟩
  obtain ⟨X, hXA, hX, hcore⟩ := notMem_PSPACE_iff_exists_infinite_isComplexityCore.mp hA
  exact ⟨X, hXA, hX, hcore.isPolySpaceCore⟩

/-- **`PSPACE`-bi-immunity in terms of machines**: a decidable problem is `PSPACE`-bi-immune
exactly when it and its complement are infinite and every decider uses superpolynomial space
almost everywhere. -/
theorem isBiImmune_PSPACE_iff_isPolySpaceCore_univ (hA : IsDecidable A enc) :
    IsBiImmune (PSPACE enc) A ↔ A.Infinite ∧ Aᶜ.Infinite ∧ IsPolySpaceCore enc A Set.univ := by
  rw [isBiImmune_iff_isComplexityCore_univ, isPolySpaceCore_iff_isComplexityCore hA]

/-- Every machine deciding a `PSPACE`-bi-immune problem uses superpolynomial space almost
everywhere. -/
theorem IsBiImmune.isPolySpaceCore_univ (h : IsBiImmune (PSPACE enc) A) :
    IsPolySpaceCore enc A Set.univ :=
  (isBiImmune_iff_isComplexityCore_univ.mp h).2.2.isPolySpaceCore

end PolySpaceCore

/-! ### Decidable `PSPACE` complexity cores via delayed diagonalization -/

namespace RecursiveSpaceCore

open Ladner

/-- **Space requirement `e`**: the problem of bit strings accepted by the machine with index `e`
within configuration budget `clock e |w|` (`(2 * |w| + 2) ^ e`) and time clock `2 ^ clock e |w|`. -/
def requirement (e : ℕ) : Set (List Bool) :=
  {w | budgetedUniversal (decodeDesc (undelimit (word e)), w.map eBit,
      2 ^ clock e w.length, clock e w.length) = ([eBit true], true)}

/-- Membership in space requirement `e`, known at stage `n`: the budget `clock e |w|` is at most
`n`, and the space-budgeted universal simulation accepts. -/
private def memReq (e n : ℕ) (w : List Bool) : Bool :=
  decide (capPow (2 * w.length + 2) e (n + 1) ≤ n) &&
    decide (budgetedUniversal (decodeDesc (undelimit (word e)), w.map eBit,
      2 ^ capPow (2 * w.length + 2) e (n + 1),
      capPow (2 * w.length + 2) e (n + 1)) = ([eBit true], true))

private theorem memReq_iff {e n : ℕ} {w : List Bool} :
    memReq e n w = true ↔ clock e w.length ≤ n ∧ w ∈ requirement e := by
  rw [memReq, capPow_gate_iff fun t => decide (budgetedUniversal
    (decodeDesc (undelimit (word e)), w.map eBit, 2 ^ t, t) = ([eBit true], true))]
  simp [requirement]

private example : memReq 0 0 [] = false := by
  rw [Bool.eq_false_iff, Ne, memReq_iff]
  intro h
  have hclk : clock 0 ([] : List Bool).length = 1 := by decide
  omega

/-- **Every space requirement is in `PSPACE`.** -/
theorem requirement_mem_PSPACE (e : ℕ) : requirement e ∈ PSPACE encBits := by
  have hbud : ComputableInPolyTime (fun w : List Bool => clock e w.length)
      encBits encUnary := by unfold clock; fun_prop
  exact ⟨_, computableInPolySpace_budgetedUniversal_eq_singleton
    (.const (decodeDesc (undelimit (word e)))) .id' hbud true, fun w => by simp [requirement]⟩

/-- **Every problem in `PSPACE encBits` is a space requirement**, with arbitrarily large index. -/
theorem exists_requirement_eq {B : Set (List Bool)} (hB : B ∈ PSPACE encBits) (N : ℕ) :
    ∃ e, N ≤ e ∧ requirement e = B := by
  obtain ⟨t, s, hs, hdec⟩ := mem_PSPACE_iff.mp hB
  obtain ⟨f, ⟨k, State, hfin, tm, htm⟩, hf⟩ := decidableInTimeAndSpace_iff.mp hdec
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  obtain ⟨c, d, hcd⟩ := hs.exists_le
  obtain ⟨K, hK⟩ := exists_budget_poly_bound eS tm c d
  obtain ⟨e, he, hdesc⟩ := exists_index_ge (desc eS eBit tm) (N + (K + K) + (d + 1))
  refine ⟨e, by omega, Set.ext fun w => ?_⟩
  have hle : K * (w.length + 1) ^ (d + 1) + K ≤ clock e w.length := by
    have h1 := le_clock (c := K + K) (e := d + 1) (i := e) (by omega) w.length
    have h2 : 1 ≤ (w.length + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    nlinarith
  obtain ⟨htime, hcfg⟩ := hK w (s w) (hcd w)
  have hts : tm.ComputesInTimeAndSpace w [f w] (t w) (s w) := by
    simpa only [encBits_apply, encBool_apply] using htm w
  have hbu := budgetedUniversal_desc_eq_singleton eS tm hts
    (htime.trans (Nat.pow_le_pow_right (by norm_num) hle)) ((hcfg hts.2.2 _).trans hle)
  simp only [requirement, Set.mem_ofPred_eq, hdesc, hbu, Prod.mk.injEq, and_true,
    List.singleton_inj, eBit.injective.eq_iff, ← hf w]

private theorem computableInPolySpace_memReq :
    ComputableInPolySpace (fun p : ℕ × ℕ × List Bool => memReq p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBool := by
  let cap : ℕ × ℕ × List Bool → ℕ := fun p => capPow (2 * p.2.2.length + 2) p.1 (p.2.1 + 1)
  have hcap : ComputableInPolyTime cap
      (encProd encUnary (encProd encUnary encBits)) encUnary := by unfold cap; fun_prop
  have hsim := computableInPolySpace_budgetedUniversal_eq_singleton
    (d := fun p : ℕ × ℕ × List Bool => decodeDesc (undelimit (word p.1)))
    (w := fun p : ℕ × ℕ × List Bool => p.2.2) (by fun_prop) (by fun_prop) hcap true
  have hcond : ComputableInPolyTime (fun p => decide (cap p ≤ p.2.1))
      (encProd encUnary (encProd encUnary encBits)) encBool := by fun_prop
  exact ((ComputableInPolySpace.of_polyTime .bool_and).comp
    ((ComputableInPolySpace.of_polyTime hcond).prod hsim)).congr fun _ => rfl

/-- The words selected by their stage. -/
def selected (d : Desc) : Set (List Bool) := DelayedDiagonal.selected memReq d

/-- **The `PSPACE` core**: the selected words of `A`. -/
def core (d : Desc) (A : Set (List Bool)) : Set (List Bool) := DelayedDiagonal.core memReq d A

/-- **The selected words form a problem in `EXPSPACE`**: the decision at each stage is
polynomial-space in the stage, and the stage of a word is found by the shared index search
(`Cslib.Complexity.Ladner.searchIndex?`). -/
theorem selected_mem_EXPSPACE (d : Desc) : selected d ∈ EXPSPACE encBits := by
  rw [selected, DelayedDiagonal.selected_eq]
  have hsearch := computableInPolyTime_searchIndex?
  have hisSome : ComputableInPolyTime (fun p : List Bool × ℕ => (searchIndex? p).isSome)
      (encProd encBits encUnary) encBool := by fun_prop
  have hgetD : ComputableInPolyTime (fun p : List Bool × ℕ => (searchIndex? p).getD 0)
      (encProd encBits encUnary) encUnary := by fun_prop
  have hsel : ComputableInPolySpace
      (fun p : List Bool × ℕ => (searchIndex? p).elim false (DelayedDiagonal.selects memReq d))
      (encProd encBits encUnary) encBool :=
    (ComputableInPolySpace.ite (.of_polyTime hisSome)
      ((DelayedDiagonal.computableInPolySpace_selects computableInPolySpace_memReq d).comp
        (.of_polyTime hgetD))
      (.of_polyTime (ComputableInPolyTime.const false))).congr fun p => by
        cases searchIndex? p <;> rfl
  simpa only [searchIndex?_two_pow, Option.elim_some] using
    setOf_mem_EXPSPACE_of_computableInPolySpace_pad hsel ComputableInPolyTime.length_bits

theorem isDecidable_selected (d : Desc) : IsDecidable (selected d) encBits :=
  isDecidable_of_mem_EXPSPACE (selected_mem_EXPSPACE d)

/-- **The `PSPACE` core of a decidable problem is decidable.** -/
theorem isDecidable_core (d : Desc) {A : Set (List Bool)} (hA : IsDecidable A encBits) :
    IsDecidable (core d A) encBits := by
  rw [core, DelayedDiagonal.core_eq]
  exact hA.inter (isDecidable_selected d)

theorem core_subset (d : Desc) (A : Set (List Bool)) : core d A ⊆ A :=
  DelayedDiagonal.core_subset memReq d A

/-- **The core is a complexity core of `A` for `PSPACE`.** -/
theorem isComplexityCore_core {d : Desc} {A : Set (List Bool)}
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w)) :
    IsComplexityCore (PSPACE encBits) A (core d A) :=
  DelayedDiagonal.isComplexityCore_core memReq_iff
    (fun _ hB => let ⟨e, _, he⟩ := exists_requirement_eq hB 0; ⟨e, he⟩) hc

/-- **The `PSPACE` core is infinite when `A ∉ PSPACE`.** -/
theorem infinite_core {d : Desc} {A : Set (List Bool)}
    (hc : ∀ w, ∃ T, ∀ t, T ≤ t → runBool d w t = some (indicator A w))
    (hA : A ∉ PSPACE encBits) : (core d A).Infinite :=
  DelayedDiagonal.infinite_core memReq_iff requirement_mem_PSPACE
    (fun _ hF => P_subset_PSPACE hF.mem_P) (fun _ hx _ hy => union_mem_PSPACE hx hy) hc hA

end RecursiveSpaceCore

/-! ### Top-level `PSPACE` complexity-core theorems and instantiations -/

/-- **Decidable problems outside `PSPACE` have infinite decidable proper polynomial-space
complexity cores.** -/
theorem exists_infinite_isDecidable_isPolySpaceCore {A : Set (List Bool)}
    (hdec : IsDecidable A encBits) (hA : A ∉ PSPACE encBits) :
    ∃ X ⊆ A, X.Infinite ∧ IsDecidable X encBits ∧ IsPolySpaceCore encBits A X := by
  obtain ⟨d, -, hc⟩ := (isDecidable_iff_isComputable_indicator.mp hdec).exists_runBool
  exact ⟨RecursiveSpaceCore.core d A, RecursiveSpaceCore.core_subset d A,
    RecursiveSpaceCore.infinite_core hc hA, RecursiveSpaceCore.isDecidable_core d hdec,
    (RecursiveSpaceCore.isComplexityCore_core hc).isPolySpaceCore⟩

/-- **A decidable problem is outside `PSPACE` exactly when it has an infinite decidable
polynomial-space complexity core inside it.** -/
theorem notMem_PSPACE_iff_exists_infinite_isDecidable_isPolySpaceCore {A : Set (List Bool)}
    (hdec : IsDecidable A encBits) :
    A ∉ PSPACE encBits ↔
      ∃ X ⊆ A, X.Infinite ∧ IsDecidable X encBits ∧ IsPolySpaceCore encBits A X :=
  ⟨exists_infinite_isDecidable_isPolySpaceCore hdec,
    fun ⟨_, _, hX, _, h⟩ hA => hX (h.finite_of_mem_PSPACE hA)⟩

/-- **Unconditional existence of a decidable problem in `EXPSPACE \ PSPACE` with an infinite
decidable proper `PSPACE`-complexity core**, from the space hierarchy separation
`PSPACE ⊊ EXPSPACE`. -/
theorem exists_mem_EXPSPACE_infinite_isDecidable_isPolySpaceCore :
    ∃ A ∈ EXPSPACE encBits, ∃ X ⊆ A, X.Infinite ∧ IsDecidable X encBits ∧
      IsPolySpaceCore encBits A X := by
  obtain ⟨A, hA, hnotPS⟩ := Set.exists_of_ssubset PSPACE_ssubset_EXPSPACE
  obtain ⟨X, hXA, hinf, hdec, hcore⟩ :=
    exists_infinite_isDecidable_isPolySpaceCore (isDecidable_of_mem_EXPSPACE hA) hnotPS
  exact ⟨A, hA, X, hXA, hinf, hdec, hcore⟩

/-- **Problems hard for `EXPSPACE` have infinite proper polynomial-space complexity cores**, since
`PSPACE ⊊ EXPSPACE` and `PSPACE` is closed under polynomial-time reductions. -/
theorem PolyTimeHard.exists_infinite_isPolySpaceCore_EXPSPACE {β : Type} {enc : β ↪ List Bool}
    {A : Set β} (h : PolyTimeHard @EXPSPACE enc A) :
    ∃ X ⊆ A, X.Infinite ∧ IsPolySpaceCore enc A X :=
  notMem_PSPACE_iff_exists_infinite_isPolySpaceCore.mp fun hA =>
    let ⟨_, hB, hBPS⟩ := Set.exists_of_ssubset PSPACE_ssubset_EXPSPACE
    hBPS ((h encBits _ hB).mem_PSPACE hA)

/-- **Under `P ≠ PSPACE`, every `PSPACE`-hard problem has an infinite proper polynomial-time
complexity core.** -/
theorem PSPACEHard.exists_infinite_isPolyTimeCore_of_P_ne_PSPACE {β : Type} {enc : β ↪ List Bool}
    {A : Set β} (h : PSPACEHard enc A) (hne : P encBits ≠ PSPACE encBits) :
    ∃ X ⊆ A, X.Infinite ∧ IsPolyTimeCore enc A X :=
  notMem_P_iff_exists_infinite_isPolyTimeCore.mp fun hA =>
    hne (P_subset_PSPACE.antisymm fun B hB => (h encBits B hB).mem_P hA)

/-- **Under `P ≠ PSPACE`, `TQBF` has an infinite proper polynomial-time complexity core.** -/
theorem TQBF.exists_infinite_isPolyTimeCore_of_P_ne_PSPACE (hne : P encBits ≠ PSPACE encBits) :
    ∃ X ⊆ TQBF, X.Infinite ∧ IsPolyTimeCore encQBF TQBF X :=
  TQBF_pspaceHard.exists_infinite_isPolyTimeCore_of_P_ne_PSPACE hne

end Cslib.Complexity
