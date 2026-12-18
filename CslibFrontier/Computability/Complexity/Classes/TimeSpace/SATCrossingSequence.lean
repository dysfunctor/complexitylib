/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.CrossingSequence
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic time–space lower bounds for `SAT` and `1-SAT` on multi-tape Turing machines

Proves unconditional quadratic time–space lower bounds `T(n) · S(n) = Ω(n²)` for `SAT` (and already
for unit-clause `1-SAT`) on canonical deterministic multi-tape Turing machines
(`Cslib.Complexity.TISP` with `Cslib.Complexity.encCNF`), using the crossing-sequence and
cut-and-paste framework of
`CslibFrontier/Computability/Machines/Turing/MultiTape/CrossingSequence.lean`.

## Construction and sharp constants

For every `j ≥ 1` and `x, y < 2 ^ (11 * j)`, we form the 1-CNF formula
`oneSATFamily j x y := [[(2^(11j) + x, true)]] ++ replicate (16j) [(0, true)] ++`
`[[(2^(11j) + y, false)]]`.
Then:
* `oneSATFamily j x y ∈ SAT ↔ x ≠ y` (and every clause has length `1`).
* Under `encCNF`, `oneSATFamily j x y` has constant encoding length `n_j = 352 * j + 38`, with
  left and right unit clauses of length `88 * j + 19` separated by a fixed buffer of length
  `176 * j`, supporting exact splicing across all `K_j = 176 * j + 1` buffer cuts.
* Pure-`ℕ` crossing-sequence counting (zero Markov averaging, zero `log₂` loss) yields
  `(176 * j + 1) * (11 * j - Nat.size (176 * j + 1)) ≤ T_move * B_M(S_eff) ≤ T(n_j) * B_M(S_eff)`
  for every `j ≥ 1`, hence `n_j ^ 2 ≤ 70 * (T(n_j) * B_M(S_eff))` for `j ≥ 30` and
  `n_j ^ 2 ≤ 66 * (T(n_j) * B_M(S_eff))` for `j ≥ 100`.

In particular, `SAT ∉ TISP encCNF t s` whenever `t(n) * (s(n) + 1) = o(n²)`, including:
* `SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊)` for all `0 ≤ β` and
  `α + β < 2`;
* `SAT ∉ TISP encCNF t (fun n => ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊)` for every `t(n) = o(n^(199/100))`;
* `SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => (Nat.log 2 n + 1) ^ d)` for all `α < 2`.

## Model scope

Because `Turing.MultiTapeTM` (`Cslib.Complexity.TISP`) has a **single sequential read-only input
tape**, Cobham's (1966) crossing-sequence argument already yields `T(n) · S(n) = Ω(n²)` for
inequality embedded in 2-variable `UnitClauseSAT` (`oneSATFamily j x y ∈ SAT ↔ x ≠ y`). By
contrast, on random-access machines (`RAM` / indexed input access), `oneSATFamily` is decidable in
`O(n log n)` time and `O(log n)` space, so random-access time–space lower bounds for `SAT` (such
as the alternation-trading bounds of [Williams2008]) are strictly incomparable with the
sequential-input lower bounds proved here.

## Main definitions

* `Cslib.Complexity.UnitClauseSAT`: satisfiable 1-CNF formulas (every clause has length `1`).
* `Cslib.Complexity.oneSATVar`, `Cslib.Complexity.oneSATFamily`: the 2-variable huge-index
  1-CNF family with constant `encCNF` length `352 * j + 38`.

## Main results

* `Cslib.Complexity.oneSATFamily_mem_SAT_iff`, `Cslib.Complexity.length_encCNF_oneSATFamily`,
  `Cslib.Complexity.splice_encCNF_oneSATFamily`: semantics, exact lengths, and buffer splicing.
* `Cslib.Complexity.time_space_mul_ge_of_decides_oneSATFamily`,
  `Cslib.Complexity.SAT_time_space_quadratic_70`,
  `Cslib.Complexity.SAT_time_space_quadratic_66`: exact pure-`ℕ` quadratic time–space product
  lower bounds on any `MultiTapeTM` deciding `SAT` under `encCNF`.
* `Cslib.Complexity.SAT_notMem_TISP_of_mul_littleO_sq_nat`,
  `Cslib.Complexity.SAT_notMem_TISP_of_mul_littleO_sq`: `SAT ∉ TISP encCNF t s` for all
  `t(n) * (s(n) + 1) = o(n²)`.
* `Cslib.Complexity.SAT_notMem_TISP_rpow_of_add_lt_two`,
  `Cslib.Complexity.SAT_notMem_TISP_sub_199_100`,
  `Cslib.Complexity.SAT_notMem_TISP_rpow_one_hundredth`,
  `Cslib.Complexity.SAT_notMem_TISP_rpow_polylog`: concrete real-exponent and polylog-space
  separations, together with their `UnitClauseSAT` counterparts.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [R. Williams, *Time-Space Tradeoffs for Counting NP Solutions Modulo Integers*][Williams2008]
  (random-access alternation-trading context, contrasted in `Model scope` above)
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Logic.PL Filter Asymptotics

/-! ### The 2-clause huge-variable `1-SAT` family -/

/-- Satisfiable 1-CNF formulas (every clause is a unit clause). -/
@[expose] def UnitClauseSAT : Set (CNF ℕ) :=
  {φ | φ.Satisfiable ∧ ∀ c ∈ φ, c.length = 1}

/-- The `(11 * j + 1)`-bit variable index `2 ^ (11 * j) + x` for `x < 2 ^ (11 * j)`. -/
@[expose] def oneSATVar (j x : ℕ) : ℕ :=
  2 ^ (11 * j) + x

/-- The unit-clause CNF formula with left clause `[(2^(11j) + x, true)]`, a buffer of `16 * j`
copies of `[(0, true)]`, and right clause `[(2^(11j) + y, false)]`. -/
@[expose] def oneSATFamily (j x y : ℕ) : CNF ℕ :=
  [[(oneSATVar j x, true)]] ++ List.replicate (16 * j) [(0, true)] ++ [[(oneSATVar j y, false)]]

lemma oneSATFamily_isOneCNF (j x y : ℕ) : ∀ c ∈ oneSATFamily j x y, c.length = 1 := by
  intro c hc
  simp only [oneSATFamily, List.mem_append, List.mem_singleton, List.mem_replicate] at hc
  rcases hc with (rfl | ⟨_, rfl⟩) | rfl <;> rfl

/-- Exact satisfiability semantics of `oneSATFamily`: satisfiable iff `x ≠ y`. -/
theorem oneSATFamily_mem_SAT_iff {j x y : ℕ} :
    oneSATFamily j x y ∈ SAT ↔ x ≠ y := by
  constructor
  · rintro ⟨σ, hσ⟩ rfl
    rw [CNF.eval_eq_true_iff] at hσ
    have h1 := hσ [(oneSATVar j x, true)] (by simp [oneSATFamily])
    have h2 := hσ [(oneSATVar j x, false)] (by simp [oneSATFamily])
    rw [Clause.eval_eq_true_iff] at h1 h2
    rcases h1 with ⟨l₁, hl₁, hσ₁⟩
    rcases h2 with ⟨l₂, hl₂, hσ₂⟩
    simp only [List.mem_singleton] at hl₁ hl₂
    subst hl₁; subst hl₂
    simp_all
  · intro hne
    refine ⟨fun v => decide (v ≠ oneSATVar j y), ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    rw [Clause.eval_eq_true_iff]
    simp only [oneSATFamily, List.mem_append, List.mem_singleton, List.mem_replicate] at hc
    rcases hc with (rfl | ⟨_, rfl⟩) | rfl
    · refine ⟨(oneSATVar j x, true), List.mem_singleton.mpr rfl, ?_⟩
      simp [oneSATVar, hne]
    · refine ⟨(0, true), List.mem_singleton.mpr rfl, ?_⟩
      have hpow : 0 < 2 ^ (11 * j) := Nat.two_pow_pos _
      have hne0 : (0 : ℕ) ≠ oneSATVar j y := by unfold oneSATVar; omega
      simp [hne0]
    · refine ⟨(oneSATVar j y, false), List.mem_singleton.mpr rfl, ?_⟩
      simp

theorem oneSATFamily_mem_UnitClauseSAT_iff {j x y : ℕ} :
    oneSATFamily j x y ∈ UnitClauseSAT ↔ x ≠ y :=
  ⟨fun h => oneSATFamily_mem_SAT_iff.mp h.1,
    fun h => ⟨oneSATFamily_mem_SAT_iff.mpr h, oneSATFamily_isOneCNF j x y⟩⟩

/-! ### Exact `encCNF` decomposition, lengths, and buffer splicing -/

lemma size_oneSATVar {j x : ℕ} (hx : x < 2 ^ (11 * j)) :
    (oneSATVar j x).size = 11 * j + 1 := by
  have hlo : 2 ^ (11 * j) ≤ oneSATVar j x := Nat.le_add_right _ _
  have hhi : oneSATVar j x < 2 ^ (11 * j + 1) := by
    rw [pow_succ, oneSATVar]; omega
  have h1 : 11 * j < (oneSATVar j x).size := Nat.lt_size.mpr hlo
  have h2 : (oneSATVar j x).size ≤ 11 * j + 1 := Nat.size_le.mpr hhi
  omega

lemma length_encCNF_singleton_unit (v : ℕ) (b : Bool) :
    (encCNF [[(v, b)]]).length = 8 * v.size + 11 := by
  change (encList (encList (encProd encNat encBool)) [[(v, b)]]).length = _
  rw [length_encList]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [length_encList]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    length_encProd, encNat_apply, encBool_apply, List.length_singleton, Nat.size_eq_bits_len]
  omega

lemma length_encCNF_buffer (j : ℕ) :
    (encCNF (List.replicate (16 * j) [(0, true)])).length = 176 * j := by
  change (encList (encList (encProd encNat encBool))
    (List.replicate (16 * j) [(0, true)])).length = _
  rw [length_encList, List.map_replicate, List.sum_replicate, smul_eq_mul]
  have h1 : 2 * (encList (encProd encNat encBool) [(0, true)]).length + 1 = 11 := by
    rw [length_encList]
    simp [encNat_apply, encBool_apply]
  rw [h1]
  omega

lemma encCNF_oneSATFamily_eq (j x y : ℕ) :
    encCNF (oneSATFamily j x y) =
      encCNF [[(oneSATVar j x, true)]] ++
        encCNF (List.replicate (16 * j) [(0, true)]) ++
        encCNF [[(oneSATVar j y, false)]] := by
  unfold oneSATFamily encCNF
  rw [encList_append, encList_append]

/-- Every formula `oneSATFamily j x y` (`x, y < 2 ^ (11 * j)`) has exact `encCNF` length
`352 * j + 38`. -/
theorem length_encCNF_oneSATFamily {j x y : ℕ}
    (hx : x < 2 ^ (11 * j)) (hy : y < 2 ^ (11 * j)) :
    (encCNF (oneSATFamily j x y)).length = 352 * j + 38 := by
  rw [encCNF_oneSATFamily_eq, List.length_append, List.length_append,
    length_encCNF_singleton_unit, length_encCNF_buffer, length_encCNF_singleton_unit,
    size_oneSATVar hx, size_oneSATVar hy]
  omega

/-- Exact splicing across all `176 * j + 1` cuts in the buffer `88 * j + 19 ≤ p ≤ 264 * j + 19`. -/
theorem splice_encCNF_oneSATFamily {j x x' p : ℕ}
    (hx : x < 2 ^ (11 * j)) (hx' : x' < 2 ^ (11 * j))
    (hp1 : 88 * j + 19 ≤ p) (hp2 : p ≤ 264 * j + 19) :
    (encCNF (oneSATFamily j x x)).take p ++ (encCNF (oneSATFamily j x' x')).drop p =
      encCNF (oneSATFamily j x x') := by
  set u := encCNF [[(oneSATVar j x, true)]]
  set u' := encCNF [[(oneSATVar j x', true)]]
  set buf := encCNF (List.replicate (16 * j) [(0, true)])
  set v := encCNF [[(oneSATVar j x, false)]]
  set v' := encCNF [[(oneSATVar j x', false)]]
  have hu : u.length = 88 * j + 19 := by
    rw [length_encCNF_singleton_unit, size_oneSATVar hx]; omega
  have hu' : u'.length = 88 * j + 19 := by
    rw [length_encCNF_singleton_unit, size_oneSATVar hx']; omega
  have hbuf : buf.length = 176 * j := length_encCNF_buffer j
  rw [encCNF_oneSATFamily_eq, encCNF_oneSATFamily_eq, encCNF_oneSATFamily_eq]
  change (u ++ buf ++ v).take p ++ (u' ++ buf ++ v').drop p = u ++ buf ++ v'
  have htake : (u ++ buf ++ v).take p = u ++ buf.take (p - (88 * j + 19)) := by
    rw [List.append_assoc u buf v, List.take_append, List.take_of_length_le (by omega), hu,
      List.take_append_of_le_length (by omega)]
  have hdrop : (u' ++ buf ++ v').drop p = buf.drop (p - (88 * j + 19)) ++ v' := by
    rw [List.append_assoc u' buf v', List.drop_append, List.drop_eq_nil_of_le (by omega),
      List.nil_append, hu', List.drop_append_of_le_length (by omega)]
  rw [htake, hdrop, List.append_assoc, ← List.append_assoc (buf.take _), List.take_append_drop,
    List.append_assoc]

/-! ### Pure-`ℕ` counting helpers -/

private lemma sum_pow_le_two_mul_pow {I : ℕ} (hI : 2 ≤ I) (c : ℕ) :
    ∑ ℓ ∈ Finset.range (c + 1), I ^ ℓ ≤ 2 * I ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ]
    have h1 : 2 * I ^ c ≤ I * I ^ c := Nat.mul_le_mul_right _ hI
    have h2 : I * I ^ c = I ^ (c + 1) := by rw [pow_succ']
    omega

private lemma exists_le_div_of_sum_le {α : Type*} {P : Finset α} (hP : P.Nonempty)
    {f : α → ℕ} {M : ℕ} (hsum : ∑ p ∈ P, f p ≤ M) :
    ∃ p ∈ P, f p ≤ M / P.card := by
  by_contra h
  push Not at h
  have hlt : ∀ p ∈ P, M / P.card + 1 ≤ f p := fun p hp => h p hp
  have hge : P.card * (M / P.card + 1) ≤ ∑ p ∈ P, f p := by
    simpa [smul_eq_mul] using Finset.card_nsmul_le_sum P f (M / P.card + 1) hlt
  have hdiv : M < P.card * (M / P.card + 1) := by
    have hmod := Nat.div_add_mod M P.card
    have hmod_lt : M % P.card < P.card := Nat.mod_lt M hP.card_pos
    nlinarith
  omega

private lemma computes_output_unique {k : ℕ} {Symbol State : Type*}
    (tm : MultiTapeTM k Symbol State) {w out₁ out₂ : List Symbol}
    (h₁ : tm.Computes w out₁) (h₂ : tm.Computes w out₂) : out₁ = out₂ := by
  rcases h₁ with ⟨u₁, hh₁, ho₁⟩
  rcases h₂ with ⟨u₂, hh₂, ho₂⟩
  rcases le_total u₁ u₂ with h | h
  · rw [← ho₁, ← ho₂, runFrom_eq_of_halt tm _ h hh₁]
  · rw [← ho₁, ← ho₂, runFrom_eq_of_halt tm _ h hh₂]

/-! ### Master pure-`ℕ` crossing-sequence lower bound -/

/-- **Master pure-`ℕ` time–space product lower bound.**
If `tm : MultiTapeTM k Bool State` (`[Finite State]`) decides any language `L : Set (CNF ℕ)` that
agrees with `SAT` on `oneSATFamily j` within time `T` and space `S` under `encCNF`, then for
`n = 352 * j + 38` and `S_eff = min (S n) (k * (T n + 1))`, the worst-case move count `T_move ≤ T n`
over diagonal instances satisfies
`(176 * j + 1) * (11 * j - Nat.size (176 * j + 1)) ≤ T_move * B_M(S_eff) ≤ T n * B_M(S_eff)`. -/
theorem time_space_mul_ge_of_decides_oneSATFamily {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) {L : Set (CNF ℕ)} {T S : ℕ → ℕ}
    (hdec : ∀ φ : CNF ℕ, tm.ComputesInTimeAndSpace (encCNF φ) [indicator L φ]
      (T (encCNF φ).length) (S (encCNF φ).length))
    {j : ℕ} (hj : 1 ≤ j)
    (hL : ∀ x y, x < 2 ^ (11 * j) → y < 2 ^ (11 * j) → (oneSATFamily j x y ∈ L ↔ x ≠ y)) :
    let n := 352 * j + 38
    let S_eff := min (S n) (k * (T n + 1))
    let T_move := (Finset.univ : Finset (Fin (2 ^ (11 * j)))).sup fun x =>
      moveStepCount tm (encCNF (oneSATFamily j x.val x.val)) (T n)
    (176 * j + 1) * (11 * j - Nat.size (176 * j + 1)) ≤
        T_move * snapshotBitBudget k State S_eff ∧
      T_move ≤ T n := by
  classical
  let _ : Fintype State := Fintype.ofFinite State
  set n := 352 * j + 38
  set m := 11 * j
  set K := 176 * j + 1
  set S_eff := min (S n) (k * (T n + 1))
  set B := snapshotBitBudget k State S_eff
  set T_move := (Finset.univ : Finset (Fin (2 ^ m))).sup fun x =>
    moveStepCount tm (encCNF (oneSATFamily j x.val x.val)) (T n)
  have hT_move_le : T_move ≤ T n := by
    refine Finset.sup_le fun x _ => moveStepCount_le tm _ (T n)
  set P : Finset ℕ := Finset.Icc (88 * j + 19) (264 * j + 19)
  have hP_card : P.card = K := by
    simp only [P, Nat.card_Icc, K]
    omega
  have hP_nonempty : P.Nonempty := Finset.card_pos.mp (by rw [hP_card]; omega)
  have hw_len (x : Fin (2 ^ m)) : (encCNF (oneSATFamily j x.val x.val)).length = n :=
    length_encCNF_oneSATFamily x.isLt x.isLt
  have hcomp_diag (x : Fin (2 ^ m)) :
      tm.ComputesInTimeAndSpace (encCNF (oneSATFamily j x.val x.val)) [false] (T n) (S n) := by
    have h := hdec (oneSATFamily j x.val x.val)
    rw [hw_len x] at h
    have hnot : oneSATFamily j x.val x.val ∉ L := by
      rw [hL x.val x.val x.isLt x.isLt]
      exact not_not.mpr rfl
    simpa [indicator, hnot] using h
  -- Effective space satisfies `k ≤ S_eff` using `x = 0`.
  have hkS : k ≤ S_eff :=
    (runsInSpace_effective tm (hcomp_diag ⟨0, Nat.two_pow_pos m⟩)).2
  -- For each `x`, pick a buffer cut `p*(x) ∈ P` with crossing count `≤ T_move / K`.
  have hex_cut : ∀ x : Fin (2 ^ m),
      ∃ p ∈ P, crossingCount tm (encCNF (oneSATFamily j x.val x.val)) (T n) p ≤ T_move / K := by
    intro x
    have hsum : ∑ p ∈ P, crossingCount tm (encCNF (oneSATFamily j x.val x.val)) (T n) p ≤
        T_move :=
      (sum_crossingCount_le_moveStepCount tm _ (T n) P).trans
        (Finset.le_sup (f := fun y : Fin (2 ^ m) =>
          moveStepCount tm (encCNF (oneSATFamily j y.val y.val)) (T n)) (Finset.mem_univ x))
    rw [← hP_card]
    exact exists_le_div_of_sum_le hP_nonempty hsum
  choose pStar hpStar_mem hpStar_cnt using hex_cut
  set c_max := T_move / K
  -- Build the injective map `F` into cuts × bounded-length encoded crossing sequences.
  let Cod := {p : ℕ // p ∈ P} ×
    (ℓ : Fin (c_max + 1)) × (Fin ℓ.val → CanonicalSnapshot k State S_eff)
  let F : Fin (2 ^ m) → Cod := fun x =>
    let w := encCNF (oneSATFamily j x.val x.val)
    let p := pStar x
    let cs := crossingTimes tm w (T n) p
    let ℓ : Fin (c_max + 1) := ⟨cs.length, Nat.lt_succ_of_le (hpStar_cnt x)⟩
    let seq : Fin ℓ.val → CanonicalSnapshot k State S_eff := fun r =>
      encodeSnap S_eff
        ⟨(tm.runFrom (tm.initCfg w) (cs[r.val]'r.isLt + 1)).workOutputSnap,
          snapshotFits_runFrom tm (hcomp_diag x) _⟩
    (⟨p, hpStar_mem x⟩, ⟨ℓ, seq⟩)
  have hF_inj : Function.Injective F := by
    intro x x' heq
    have hp_eq : pStar x = pStar x' := congrArg (fun z : Cod => z.1.val) heq
    set p := pStar x
    have hsigma : (F x).2 = (F x').2 := congrArg Prod.snd heq
    have hlen_eq :
        (crossingTimes tm (encCNF (oneSATFamily j x.val x.val)) (T n) p).length =
          (crossingTimes tm (encCNF (oneSATFamily j x'.val x'.val)) (T n) p).length := by
      have h1 := congrArg (fun z : (ℓ : Fin (c_max + 1)) × _ => z.1.val) hsigma
      simpa [F, p, hp_eq] using h1
    have hcs_eq :
        crossingSeq tm (encCNF (oneSATFamily j x.val x.val)) (T n) p =
          crossingSeq tm (encCNF (oneSATFamily j x'.val x'.val)) (T n) p := by
      refine List.ext_getElem (by simp [crossingSeq, hlen_eq]) fun r hr₁ hr₂ => ?_
      have hr₁' :
          r < (crossingTimes tm (encCNF (oneSATFamily j x.val x.val)) (T n) p).length := by
        simpa [crossingSeq] using hr₁
      have hr₂' :
          r < (crossingTimes tm (encCNF (oneSATFamily j x'.val x'.val)) (T n) p).length := by
        simpa [crossingSeq] using hr₂
      set tx := (crossingTimes tm (encCNF (oneSATFamily j x.val x.val)) (T n) p)[r]'hr₁'
      set tx' := (crossingTimes tm (encCNF (oneSATFamily j x'.val x'.val)) (T n) p)[r]'hr₂'
      have henc_eq :
          encodeSnap S_eff
              ⟨(tm.runFrom (tm.initCfg (encCNF (oneSATFamily j x.val x.val)))
                  (tx + 1)).workOutputSnap,
                snapshotFits_runFrom tm (hcomp_diag x) _⟩ =
            encodeSnap S_eff
              ⟨(tm.runFrom (tm.initCfg (encCNF (oneSATFamily j x'.val x'.val)))
                  (tx' + 1)).workOutputSnap,
                snapshotFits_runFrom tm (hcomp_diag x') _⟩ := by
        have haux : ∀ {ℓ₁ ℓ₂ : Fin (c_max + 1)}
            {g₁ : Fin ℓ₁.val → CanonicalSnapshot k State S_eff}
            {g₂ : Fin ℓ₂.val → CanonicalSnapshot k State S_eff}
            (_ : (⟨ℓ₁, g₁⟩ :
                (ℓ : Fin (c_max + 1)) × (Fin ℓ.val → CanonicalSnapshot k State S_eff)) =
              ⟨ℓ₂, g₂⟩)
            (h1 : r < ℓ₁.val) (h2 : r < ℓ₂.val), g₁ ⟨r, h1⟩ = g₂ ⟨r, h2⟩ := by
          intro ℓ₁ ℓ₂ g₁ g₂ h h1 h2
          cases h; rfl
        have hstep := haux hsigma (by simpa [F, p] using hr₁') (by simpa [F, p, hp_eq] using hr₂')
        simpa [F, p, hp_eq, tx, tx'] using hstep
      have hsub := encodeSnap_injective S_eff henc_eq
      simpa [crossingSeq] using congrArg Subtype.val hsub
    have hp_bounds : 88 * j + 19 ≤ p ∧ p ≤ 264 * j + 19 := Finset.mem_Icc.mp (hpStar_mem x)
    have hT_x := (hcomp_diag x).runFrom_of_le le_rfl
    have hT_x' := (hcomp_diag x').runFrom_of_le le_rfl
    have hcut := cutAndPaste_computes tm
      (hlen := (hw_len x).trans (hw_len x').symm)
      (hp1 := by omega)
      (hp2 := by rw [hw_len x]; omega)
      hT_x.1 hT_x.2 hT_x'.1 hT_x'.2 hcs_eq
    rw [splice_encCNF_oneSATFamily x.isLt x'.isLt hp_bounds.1 hp_bounds.2] at hcut
    have hdec_xx' := (hdec (oneSATFamily j x.val x'.val)).1
    have hout : [indicator L (oneSATFamily j x.val x'.val)] = [false] :=
      computes_output_unique tm hdec_xx' hcut
    have hfalse : indicator L (oneSATFamily j x.val x'.val) = false := by
      simpa using hout
    have hnotL : oneSATFamily j x.val x'.val ∉ L := by
      by_contra hmem
      simp [indicator, hmem] at hfalse
    have heq_val : x.val = x'.val := by
      by_contra hne
      exact hnotL ((hL x.val x'.val x.isLt x'.isLt).mpr hne)
    exact Fin.ext heq_val
  -- Pure-`ℕ` counting via `Fintype.card_le_of_injective`.
  set I := Fintype.card (CanonicalSnapshot k State S_eff)
  have hI_ge : 2 ≤ I := two_le_card_canonicalSnapshot hkS
  have hI_lt : I < 2 ^ B := card_canonicalSnapshot_lt_two_pow k S_eff State
  have hcard_le : 2 ^ m ≤ Fintype.card Cod := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective F hF_inj
  have hcard_cod : Fintype.card Cod = K * ∑ ℓ ∈ Finset.range (c_max + 1), I ^ ℓ := by
    simp only [Cod, Fintype.card_prod, Fintype.card_coe, hP_card, Fintype.card_sigma,
      Fintype.card_fun, Fintype.card_fin, Finset.sum_fin_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hlt : ℓ < c_max + 1 := Finset.mem_range.mp hℓ
    simp [hlt, I]
  have hpow_lt : 2 ^ m < 2 ^ (1 + Nat.size K + B * c_max) := by
    have hK_lt : K < 2 ^ Nat.size K := Nat.lt_size_self K
    have hI_pow : I ^ c_max ≤ 2 ^ (B * c_max) := by
      calc I ^ c_max ≤ (2 ^ B) ^ c_max := Nat.pow_le_pow_left hI_lt.le _
        _ = 2 ^ (B * c_max) := by rw [← pow_mul]
    have hpos : 0 < 2 * 2 ^ (B * c_max) := by positivity
    calc 2 ^ m
        ≤ K * ∑ ℓ ∈ Finset.range (c_max + 1), I ^ ℓ := hcard_cod ▸ hcard_le
      _ ≤ K * (2 * I ^ c_max) := Nat.mul_le_mul_left K (sum_pow_le_two_mul_pow hI_ge c_max)
      _ ≤ K * (2 * 2 ^ (B * c_max)) := Nat.mul_le_mul_left K (Nat.mul_le_mul_left 2 hI_pow)
      _ < 2 ^ Nat.size K * (2 * 2 ^ (B * c_max)) := Nat.mul_lt_mul_of_pos_right hK_lt hpos
      _ = 2 ^ (1 + Nat.size K + B * c_max) := by
          rw [pow_add, pow_add, pow_one]; ring
  have hm_lt : m < 1 + Nat.size K + B * c_max :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow_lt
  have hsub : m - Nat.size K ≤ B * c_max := by omega
  have hmul : K * (m - Nat.size K) ≤ T_move * B := by
    calc K * (m - Nat.size K)
        ≤ K * (B * (T_move / K)) := Nat.mul_le_mul_left K hsub
      _ = (K * (T_move / K)) * B := by ring
      _ ≤ T_move * B := Nat.mul_le_mul_right B (Nat.mul_div_le T_move K)
  exact ⟨hmul, hT_move_le⟩

/-! ### Explicit quadratic constants (`1 / 70` for `j ≥ 30`, `1 / 66` for `j ≥ 100`) -/

private lemma cut_count_lt_two_pow_div (step j₀ : ℕ) (hstep : 0 < step)
    (hbase : ∀ j, j₀ ≤ j → j < j₀ + step → 176 * j + 1 < 2 ^ (j / step))
    (hstep_le : 176 * step ≤ 176 * j₀ + 1) :
    ∀ j : ℕ, j₀ ≤ j → 176 * j + 1 < 2 ^ (j / step) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_cases h : j < j₀ + step
    · exact hbase j hj h
    · have hrec := ih (j - step) (by omega) (by omega)
      have hdiv : j / step = (j - step) / step + 1 := by
        have h1 : j = (j - step) + step := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_div_right _ hstep]
      have hstep_j : 176 * j + 1 ≤ 2 * (176 * (j - step) + 1) := by omega
      rw [hdiv, pow_succ]
      omega

private lemma quadratic_const_of_decides_oneSATFamily {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) {L : Set (CNF ℕ)} {T S : ℕ → ℕ}
    (hdec : ∀ φ : CNF ℕ, tm.ComputesInTimeAndSpace (encCNF φ) [indicator L φ]
      (T (encCNF φ).length) (S (encCNF φ).length))
    {j C step : ℕ} (hj : 1 ≤ j) (hstep : 0 < step)
    (hL : ∀ x y, x < 2 ^ (11 * j) → y < 2 ^ (11 * j) → (oneSATFamily j x y ∈ L ↔ x ≠ y))
    (hsize_lt : 176 * j + 1 < 2 ^ (j / step))
    (harith : step * (352 * j + 38) ^ 2 ≤ C * (176 * j + 1) * ((11 * step - 1) * j)) :
    (352 * j + 38) ^ 2 ≤
      C * (T (352 * j + 38) *
        snapshotBitBudget k State (min (S (352 * j + 38)) (k * (T (352 * j + 38) + 1)))) := by
  obtain ⟨hmain, hTle⟩ := time_space_mul_ge_of_decides_oneSATFamily tm hdec (j := j) hj hL
  have hprod : (176 * j + 1) * (11 * j - Nat.size (176 * j + 1)) ≤
      T (352 * j + 38) *
        snapshotBitBudget k State (min (S (352 * j + 38)) (k * (T (352 * j + 38) + 1))) :=
    hmain.trans (Nat.mul_le_mul_right _ hTle)
  have hsize : Nat.size (176 * j + 1) ≤ j / step := Nat.size_le.mpr hsize_lt
  have hdiv_le : step * (j / step) ≤ j := Nat.mul_div_le j step
  have hsm : (11 * step - 1) * j ≤ step * (11 * j - Nat.size (176 * j + 1)) := by
    have hmul : step * Nat.size (176 * j + 1) ≤ j :=
      (Nat.mul_le_mul_left step hsize).trans hdiv_le
    have h11 : 1 ≤ 11 * step := by omega
    have hsub1 : (11 * step - 1) * j = 11 * step * j - j := by
      rw [Nat.sub_mul, one_mul]
    have hsub2 : step * (11 * j - Nat.size (176 * j + 1)) =
        11 * step * j - step * Nat.size (176 * j + 1) := by
      rw [Nat.mul_sub_left_distrib]; ring_nf
    rw [hsub1, hsub2]
    omega
  have hstep_ineq : step * (352 * j + 38) ^ 2 ≤
      step * (C * ((176 * j + 1) * (11 * j - Nat.size (176 * j + 1)))) := by
    have h1 : C * (176 * j + 1) * ((11 * step - 1) * j) ≤
        C * (176 * j + 1) * (step * (11 * j - Nat.size (176 * j + 1))) :=
      Nat.mul_le_mul_left _ hsm
    linarith
  have hC : (352 * j + 38) ^ 2 ≤ C * ((176 * j + 1) * (11 * j - Nat.size (176 * j + 1))) :=
    Nat.le_of_mul_le_mul_left hstep_ineq hstep
  exact hC.trans (Nat.mul_le_mul_left C hprod)

/-- Concrete `1 / 70` quadratic time–space lower bound for `SAT` (valid for all `j ≥ 30`,
`n_j = 352 * j + 38 ≥ 10598`). -/
theorem SAT_time_space_quadratic_70 {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) {T S : ℕ → ℕ}
    (hdec : ∀ φ : CNF ℕ, tm.ComputesInTimeAndSpace (encCNF φ) [indicator SAT φ]
      (T (encCNF φ).length) (S (encCNF φ).length))
    {j : ℕ} (hj : 30 ≤ j) :
    (352 * j + 38) ^ 2 ≤
      70 * (T (352 * j + 38) *
        snapshotBitBudget k State (min (S (352 * j + 38)) (k * (T (352 * j + 38) + 1)))) :=
  quadratic_const_of_decides_oneSATFamily tm hdec (by omega) (step := 2) (by omega)
    (fun _ _ _ _ => oneSATFamily_mem_SAT_iff)
    (cut_count_lt_two_pow_div 2 30 (by omega) (fun n hn1 hn2 => by interval_cases n <;> norm_num)
      (by omega) j hj)
    (by nlinarith)

/-- General sharp `1 / 66` quadratic lower bound for any language agreeing with `SAT` on
`oneSATFamily j` (`j ≥ 100`, `n_j = 352 * j + 38 ≥ 35238`). -/
theorem quadratic_66_of_decides_oneSATFamily {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) {L : Set (CNF ℕ)} {T S : ℕ → ℕ}
    (hdec : ∀ φ : CNF ℕ, tm.ComputesInTimeAndSpace (encCNF φ) [indicator L φ]
      (T (encCNF φ).length) (S (encCNF φ).length))
    {j : ℕ} (hj : 100 ≤ j)
    (hL : ∀ x y, x < 2 ^ (11 * j) → y < 2 ^ (11 * j) → (oneSATFamily j x y ∈ L ↔ x ≠ y)) :
    (352 * j + 38) ^ 2 ≤
      66 * (T (352 * j + 38) *
        snapshotBitBudget k State (min (S (352 * j + 38)) (k * (T (352 * j + 38) + 1)))) :=
  quadratic_const_of_decides_oneSATFamily tm hdec (by omega) (step := 5) (by omega) hL
    (cut_count_lt_two_pow_div 5 100 (by omega) (fun n hn1 hn2 => by interval_cases n <;> norm_num)
      (by omega) j hj)
    (by nlinarith)

/-- Sharp concrete `1 / 66` quadratic time–space lower bound for `SAT` (valid for all `j ≥ 100`,
`n_j = 352 * j + 38 ≥ 35238`). -/
theorem SAT_time_space_quadratic_66 {k : ℕ} {State : Type} [Finite State]
    (tm : MultiTapeTM k Bool State) {T S : ℕ → ℕ}
    (hdec : ∀ φ : CNF ℕ, tm.ComputesInTimeAndSpace (encCNF φ) [indicator SAT φ]
      (T (encCNF φ).length) (S (encCNF φ).length))
    {j : ℕ} (hj : 100 ≤ j) :
    (352 * j + 38) ^ 2 ≤
      66 * (T (352 * j + 38) *
        snapshotBitBudget k State (min (S (352 * j + 38)) (k * (T (352 * j + 38) + 1)))) :=
  quadratic_66_of_decides_oneSATFamily tm hdec hj (fun _ _ _ _ => oneSATFamily_mem_SAT_iff)

/-! ### Unconditional `TISP` separations for `SAT` and `1-SAT` -/

/-- Pure-`ℕ` `TISP` lower bound for any language agreeing with `SAT` on `oneSATFamily`: whenever
`t(n) * (s(n) + 1) = o(n²)` (including degenerate `t(n) = 0, s(n) = n²`), `L ∉ TISP encCNF t s`. -/
theorem notMem_TISP_of_decides_oneSATFamily {L : Set (CNF ℕ)}
    (hL : ∀ j x y, 1 ≤ j → x < 2 ^ (11 * j) → y < 2 ^ (11 * j) →
      (oneSATFamily j x y ∈ L ↔ x ≠ y))
    {t s : ℕ → ℕ}
    (ho : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C * (t n * (s n + 1)) < n ^ 2) :
    L ∉ TISP encCNF t s := by
  intro hmem
  obtain ⟨c, ⟨k, State, hFin, tm, htm⟩, -⟩ := mem_TISP_iff_computableInO.mp hmem
  let T : ℕ → ℕ := fun n => c * (t n + 1)
  let S : ℕ → ℕ := fun n => c * (s n + 1)
  let Q0 := Nat.size (3 * (Nat.card State + 1))
  let D₀ := c * snapshotBitBudget k State (k * (c + 1))
  let D₁ := (2 * c) * (Q0 + (3 * k + 2) * (c + 1))
  have hbound : ∀ n : ℕ,
      T n * snapshotBitBudget k State (min (S n) (k * (T n + 1))) ≤
        D₀ + D₁ * (t n * (s n + 1)) := by
    intro n
    rcases Nat.eq_zero_or_pos (t n) with ht0 | htpos
    · have hTn : T n = c := by simp [T, ht0]
      have hSeff : min (S n) (k * (T n + 1)) ≤ k * (c + 1) := by
        rw [hTn]; exact min_le_right _ _
      have hB := snapshotBitBudget_mono k State hSeff
      calc T n * snapshotBitBudget k State (min (S n) (k * (T n + 1)))
          = c * snapshotBitBudget k State (min (S n) (k * (T n + 1))) := by rw [hTn]
        _ ≤ c * snapshotBitBudget k State (k * (c + 1)) := Nat.mul_le_mul_left c hB
        _ ≤ D₀ + D₁ * (t n * (s n + 1)) := Nat.le_add_right _ _
    · have hTn : T n ≤ (2 * c) * t n := by
        dsimp only [T]
        have : c ≤ c * t n := Nat.le_mul_of_pos_right c htpos
        nlinarith
      have hSeff : min (S n) (k * (T n + 1)) + 1 ≤ (c + 1) * (s n + 1) := by
        have hle : min (S n) (k * (T n + 1)) ≤ c * (s n + 1) := min_le_left _ _
        nlinarith
      have hB : snapshotBitBudget k State (min (S n) (k * (T n + 1))) ≤
          (Q0 + (3 * k + 2) * (c + 1)) * (s n + 1) := by
        have h1 := snapshotBitBudget_le k State (min (S n) (k * (T n + 1)))
        have h2 : (3 * k + 2) * (min (S n) (k * (T n + 1)) + 1) ≤
            (3 * k + 2) * ((c + 1) * (s n + 1)) := Nat.mul_le_mul_left _ hSeff
        have h3 : Q0 ≤ Q0 * (s n + 1) := Nat.le_mul_of_pos_right Q0 (Nat.succ_pos _)
        dsimp only [Q0] at h3 ⊢
        nlinarith
      calc T n * snapshotBitBudget k State (min (S n) (k * (T n + 1)))
          ≤ ((2 * c) * t n) * ((Q0 + (3 * k + 2) * (c + 1)) * (s n + 1)) :=
            Nat.mul_le_mul hTn hB
        _ = D₁ * (t n * (s n + 1)) := by dsimp only [D₁]; ring
        _ ≤ D₀ + D₁ * (t n * (s n + 1)) := Nat.le_add_left _ _
  obtain ⟨N, hN⟩ := ho (132 * D₁ + 1)
  set j := max 100 (max N (132 * D₀ + 1))
  have hj100 : 100 ≤ j := le_max_left _ _
  have hjN : N ≤ 352 * j + 38 := by
    have : N ≤ j := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hjD0 : 132 * D₀ < (352 * j + 38) ^ 2 := by
    have : 132 * D₀ + 1 ≤ j := (le_max_right _ _).trans (le_max_right _ _)
    nlinarith
  have hdec' : ∀ φ : CNF ℕ, tm.ComputesInTimeAndSpace (encCNF φ) [indicator L φ]
      (T (encCNF φ).length) (S (encCNF φ).length) := fun φ => by
    simpa only [encBool_apply] using htm φ
  have hlb := quadratic_66_of_decides_oneSATFamily tm hdec' hj100
    (fun x y hx hy => hL j x y (by omega) hx hy)
  have hub := hbound (352 * j + 38)
  have hsmall := hN (352 * j + 38) hjN
  nlinarith

/-- Pure-`ℕ` `TISP` lower bound for `SAT`: whenever `∀ C, ∃ N, ∀ n ≥ N, C * (t n * (s n + 1)) < n²`,
`SAT ∉ TISP encCNF t s`. -/
theorem SAT_notMem_TISP_of_mul_littleO_sq_nat {t s : ℕ → ℕ}
    (ho : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C * (t n * (s n + 1)) < n ^ 2) :
    SAT ∉ TISP encCNF t s :=
  notMem_TISP_of_decides_oneSATFamily (fun _ _ _ _ _ _ => oneSATFamily_mem_SAT_iff) ho

/-- Pure-`ℕ` `TISP` lower bound for unit-clause `1-SAT`. -/
theorem UnitClauseSAT_notMem_TISP_of_mul_littleO_sq_nat {t s : ℕ → ℕ}
    (ho : ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C * (t n * (s n + 1)) < n ^ 2) :
    UnitClauseSAT ∉ TISP encCNF t s :=
  notMem_TISP_of_decides_oneSATFamily (fun _ _ _ _ _ _ => oneSATFamily_mem_UnitClauseSAT_iff) ho

private lemma littleO_sq_nat_of_isLittleO {t s : ℕ → ℕ}
    (ho : (fun n : ℕ => ((t n * (s n + 1) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ))) :
    ∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, C * (t n * (s n + 1)) < n ^ 2 := by
  intro C
  have hpos : (0 : ℝ) < (1 : ℝ) / ((C : ℝ) + 1) := by positivity
  have hev := (Asymptotics.isLittleO_iff.mp ho) hpos
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hbound := hN₀ n hn0
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hbound
  have hC1_pos : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  have hn2_pos : (0 : ℝ) < ((n ^ 2 : ℕ) : ℝ) := by positivity
  have hmul : ((C : ℝ) + 1) * ((t n * (s n + 1) : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hbound hC1_pos.le
    have hcancel : ((C : ℝ) + 1) * (1 / ((C : ℝ) + 1) * ((n ^ 2 : ℕ) : ℝ)) = ((n ^ 2 : ℕ) : ℝ) := by
      field_simp [hC1_pos.ne']
    linarith
  have hstrict : ((C * (t n * (s n + 1)) : ℕ) : ℝ) < ((n ^ 2 : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    by_cases hz : t n * (s n + 1) = 0
    · rw [hz, Nat.cast_zero, mul_zero]; exact hn2_pos
    · have htz : (0 : ℝ) < ((t n * (s n + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
      nlinarith
  exact_mod_cast hstrict

/-- Asymptotic `IsLittleO` `TISP` lower bound for `SAT`: whenever `t(n) * (s(n) + 1) = o(n²)`,
`SAT ∉ TISP encCNF t s`. -/
theorem SAT_notMem_TISP_of_mul_littleO_sq {t s : ℕ → ℕ}
    (ho : (fun n : ℕ => ((t n * (s n + 1) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ))) :
    SAT ∉ TISP encCNF t s :=
  SAT_notMem_TISP_of_mul_littleO_sq_nat (littleO_sq_nat_of_isLittleO ho)

/-- Asymptotic `IsLittleO` `TISP` lower bound for unit-clause `1-SAT`. -/
theorem UnitClauseSAT_notMem_TISP_of_mul_littleO_sq {t s : ℕ → ℕ}
    (ho : (fun n : ℕ => ((t n * (s n + 1) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ))) :
    UnitClauseSAT ∉ TISP encCNF t s :=
  UnitClauseSAT_notMem_TISP_of_mul_littleO_sq_nat (littleO_sq_nat_of_isLittleO ho)

private lemma isLittleO_rpow_of_lt {γ : ℝ} (hγ : γ < 2) :
    (fun n : ℕ => (n : ℝ) ^ γ) =o[atTop] (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ)) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have htend : Tendsto (fun x : ℝ => x ^ (-(2 - γ))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have hcomp := htend.comp tendsto_natCast_atTop_atTop
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    change (n : ℝ) ^ (-(2 - γ)) = (n : ℝ) ^ γ / ((n ^ 2 : ℕ) : ℝ)
    rw [show -(2 - γ) = γ - 2 by ring, Real.rpow_sub hn_pos, Real.rpow_two]
    push_cast
    rfl
  · filter_upwards [eventually_ge_atTop 1] with n hn h0
    have hn_pos : (0 : ℝ) < ((n ^ 2 : ℕ) : ℝ) := by positivity
    linarith

private lemma mul_rpow_isLittleO_sq {α β : ℝ} (hβ : 0 ≤ β) (hsum : α + β < 2) :
    (fun n : ℕ => ((⌊(n : ℝ) ^ α⌋₊ * (⌊(n : ℝ) ^ β⌋₊ + 1) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ)) := by
  have hO : (fun n : ℕ => ((⌊(n : ℝ) ^ α⌋₊ * (⌊(n : ℝ) ^ β⌋₊ + 1) : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (α + β)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hα_le : (⌊(n : ℝ) ^ α⌋₊ : ℝ) ≤ (n : ℝ) ^ α :=
      Nat.floor_le (Real.rpow_nonneg hn_pos.le α)
    have hβ_le : (⌊(n : ℝ) ^ β⌋₊ : ℝ) ≤ (n : ℝ) ^ β :=
      Nat.floor_le (Real.rpow_nonneg hn_pos.le β)
    have h1_le_β : (1 : ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hnR hβ
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
    push_cast
    calc (⌊(n : ℝ) ^ α⌋₊ : ℝ) * ((⌊(n : ℝ) ^ β⌋₊ : ℝ) + 1)
        ≤ (n : ℝ) ^ α * (2 * (n : ℝ) ^ β) :=
          mul_le_mul hα_le (by linarith) (by positivity) (Real.rpow_nonneg hn_pos.le α)
      _ = 2 * ((n : ℝ) ^ α * (n : ℝ) ^ β) := by ring
      _ = 2 * (n : ℝ) ^ (α + β) := by rw [← Real.rpow_add hn_pos]
  exact hO.trans_isLittleO (isLittleO_rpow_of_lt hsum)

/-- For every `α, β : ℝ` with `0 ≤ β` and `α + β < 2`,
`SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊)`. -/
theorem SAT_notMem_TISP_rpow_of_add_lt_two {α β : ℝ} (hβ : 0 ≤ β) (hsum : α + β < 2) :
    SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊) :=
  SAT_notMem_TISP_of_mul_littleO_sq (mul_rpow_isLittleO_sq hβ hsum)

/-- For every `α, β : ℝ` with `0 ≤ β` and `α + β < 2`,
`UnitClauseSAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊)`. -/
theorem UnitClauseSAT_notMem_TISP_rpow_of_add_lt_two {α β : ℝ} (hβ : 0 ≤ β) (hsum : α + β < 2) :
    UnitClauseSAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊) :=
  UnitClauseSAT_notMem_TISP_of_mul_littleO_sq (mul_rpow_isLittleO_sq hβ hsum)

private lemma mul_one_hundredth_isLittleO_sq {t : ℕ → ℕ}
    (ht : (fun n : ℕ => (t n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ ((199 : ℝ) / 100))) :
    (fun n : ℕ => ((t n * (⌊(n : ℝ) ^ ((1 : ℝ) / 100)⌋₊ + 1) : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ => ((n ^ 2 : ℕ) : ℝ)) := by
  have hS : (fun n : ℕ => ((⌊(n : ℝ) ^ ((1 : ℝ) / 100)⌋₊ + 1 : ℕ) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 100)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) := Real.one_le_rpow hnR (by norm_num)
    have hfl : (⌊(n : ℝ) ^ ((1 : ℝ) / 100)⌋₊ : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 100) :=
      Nat.floor_le (by linarith)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
    push_cast; linarith
  have hmul := ht.mul_isBigO hS
  refine hmul.congr' (Eventually.of_forall fun n => by push_cast; rfl) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  rw [← Real.rpow_add hn_pos, show (199 : ℝ) / 100 + (1 : ℝ) / 100 = 2 by norm_num,
    Real.rpow_two]
  push_cast; ring

/-- Concrete `δ = 1 / 100` separation: for every `t : ℕ → ℕ` with `t(n) = o(n^(199/100))`,
`SAT ∉ TISP encCNF t (fun n => ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊)`. -/
theorem SAT_notMem_TISP_sub_199_100 {t : ℕ → ℕ}
    (ht : (fun n : ℕ => (t n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ ((199 : ℝ) / 100))) :
    SAT ∉ TISP encCNF t (fun n => ⌊(n : ℝ) ^ ((1 : ℝ) / 100)⌋₊) :=
  SAT_notMem_TISP_of_mul_littleO_sq (mul_one_hundredth_isLittleO_sq ht)

/-- Concrete `δ = 1 / 100` separation for unit-clause `1-SAT`. -/
theorem UnitClauseSAT_notMem_TISP_sub_199_100 {t : ℕ → ℕ}
    (ht : (fun n : ℕ => (t n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ) ^ ((199 : ℝ) / 100))) :
    UnitClauseSAT ∉ TISP encCNF t (fun n => ⌊(n : ℝ) ^ ((1 : ℝ) / 100)⌋₊) :=
  UnitClauseSAT_notMem_TISP_of_mul_littleO_sq (mul_one_hundredth_isLittleO_sq ht)

/-- For every `α < 199 / 100`,
`SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ (1 / 100 : ℝ)⌋₊)`. -/
theorem SAT_notMem_TISP_rpow_one_hundredth {α : ℝ} (hα : α < (199 : ℝ) / 100) :
    SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ ((1 : ℝ) / 100)⌋₊) :=
  SAT_notMem_TISP_rpow_of_add_lt_two (by norm_num) (by linarith)

/-- For every `α < 2` and every polylogarithmic space degree `d : ℕ`,
`SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => (Nat.log 2 n + 1) ^ d)`. -/
theorem SAT_notMem_TISP_rpow_polylog {α : ℝ} (hα : α < 2) (d : ℕ) :
    SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => (Nat.log 2 n + 1) ^ d) := by
  set β := (2 - α) / 2
  have hβ : 0 < β := by dsimp only [β]; linarith
  have hsum : α + β < 2 := by dsimp only [β]; linarith
  have hnot := SAT_notMem_TISP_rpow_of_add_lt_two hβ.le hsum
  intro hmem
  apply hnot
  -- Compare `(Nat.log 2 n + 1) ^ d` against `⌊n ^ β⌋₊` via `isLittleO_log_rpow_atTop`.
  have hlog_o : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (β / (d + 1 : ℕ))) :=
    isLittleO_log_rpow_atTop (by positivity)
  have hev := (Asymptotics.isLittleO_iff.mp hlog_o) (show (0 : ℝ) < Real.log 2 by
    exact Real.log_pos (by norm_num))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X, hX⟩ := hev
  set N₀ := max 2 (Nat.ceil X)
  have hbound : ∀ n ≥ N₀, (Nat.log 2 n + 1) ^ d ≤ 2 ^ d * ⌊(n : ℝ) ^ β⌋₊ + 2 ^ d := by
    intro n hn
    have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
    have hnX : X ≤ (n : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : Real.log (n : ℝ) ≤ Real.log 2 * (n : ℝ) ^ (β / (d + 1 : ℕ)) := by
      have h := hX (n : ℝ) hnX
      rw [Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))),
        Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _)] at h
      exact h
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnat_log : (Nat.log 2 n : ℝ) ≤ (n : ℝ) ^ (β / (d + 1 : ℕ)) := by
      have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpow
      nlinarith
    have hone_le : (1 : ℝ) ≤ (n : ℝ) ^ (β / (d + 1 : ℕ)) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
    have hbase : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (β / (d + 1 : ℕ)) := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    have hpow_le : (((Nat.log 2 n + 1) ^ d : ℕ) : ℝ) ≤ 2 ^ d * (n : ℝ) ^ β := by
      calc (((Nat.log 2 n + 1) ^ d : ℕ) : ℝ)
          = ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ d := by rw [Nat.cast_pow]
        _ ≤ (2 * (n : ℝ) ^ (β / (d + 1 : ℕ))) ^ d :=
            pow_le_pow_left₀ (by positivity) hbase d
        _ = 2 ^ d * ((n : ℝ) ^ (β / (d + 1 : ℕ))) ^ d := mul_pow _ _ _
        _ = 2 ^ d * (n : ℝ) ^ ((d : ℝ) * (β / (d + 1 : ℕ))) := by
            rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
              mul_comm (β / (d + 1 : ℕ)) (d : ℝ)]
        _ ≤ 2 ^ d * (n : ℝ) ^ β := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
            have hd1 : (0 : ℝ) < (d + 1 : ℕ) := by positivity
            rw [mul_div_assoc', div_le_iff₀ hd1]
            have : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
            nlinarith
    have hfloor : (n : ℝ) ^ β < (⌊(n : ℝ) ^ β⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hfinal : (((Nat.log 2 n + 1) ^ d : ℕ) : ℝ) <
        ((2 ^ d * ⌊(n : ℝ) ^ β⌋₊ + 2 ^ d : ℕ) : ℝ) := by
      push_cast at hpow_le ⊢
      have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      nlinarith
    exact_mod_cast hfinal.le
  set C := max (2 ^ d) ((Nat.log 2 N₀ + 1) ^ d + 1)
  have hs_le : ∀ n, (Nat.log 2 n + 1) ^ d ≤ C * ⌊(n : ℝ) ^ β⌋₊ + C := by
    intro n
    by_cases hn : N₀ ≤ n
    · have := hbound n hn
      have hC : 2 ^ d ≤ C := le_max_left _ _
      nlinarith
    · have hlog_mono : Nat.log 2 n ≤ Nat.log 2 N₀ := Nat.log_mono_right (by omega)
      have hpow_mono : (Nat.log 2 n + 1) ^ d ≤ (Nat.log 2 N₀ + 1) ^ d :=
        Nat.pow_le_pow_left (by omega) d
      have hC : (Nat.log 2 N₀ + 1) ^ d + 1 ≤ C := le_max_right _ _
      omega
  exact TISP_mono_of_le_mul_add (C := max C 1)
    (fun n => by have : 1 ≤ max C 1 := le_max_right _ _; nlinarith)
    (fun n => by have := hs_le n; have : C ≤ max C 1 := le_max_left _ _; nlinarith)
    hmem

end Cslib.Complexity
