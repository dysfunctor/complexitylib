/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resources of a stack search with a leaf oracle

The fine-grained branching algorithms run a stack search, one step at a time: when the stack is
empty the state is kept; when the node on top is a leaf, an oracle `g` is called on it and its
answer is recorded in the state; otherwise the node is expanded in place. If everything except
the oracle call is polynomial-time, one step takes polynomial time and space in the encoded state,
plus the time (respectively space) of the oracle on the node, plus a polynomial in the encoded
state and answer, the last two charged only on leaf steps (`Cslib.Complexity.searchStepCost`,
`Cslib.Complexity.exists_computableInO_searchStep`).

Iterating such a step for a polynomial-time round count from a polynomial-time initial state yields
a total machine whose time and workspace satisfy the per-round and workspace envelopes on every
input satisfying a validity predicate (`Cslib.Complexity.exists_computableInO_searchIterate`).
When the leaf oracle satisfies an exponential-times-polynomial time bound
(`Cslib.Complexity.expLeafTime`, `Cslib.Complexity.le_expLeafTime`) and the round count is
`O(2 ^ (N / M))`, the total search time combines into an exponential-times-polynomial envelope
(`Cslib.Complexity.search_exp_time_bound`).

## Main definitions

* `Cslib.Complexity.searchStepCost`: per-step resource bound of a stack search with a leaf oracle.
* `Cslib.Complexity.expLeafTime`: ceiling bound for an exponential-times-polynomial leaf runtime.

## Main results

* `Cslib.Complexity.exists_computableInO_searchStep`: the time and space of one search step.
* `Cslib.Complexity.searchStepCost_le`: pointwise bound on `searchStepCost`.
* `Cslib.Complexity.exists_computableInO_searchIterate`: iterating a `searchStepCost`-bounded step
  for `rounds x` rounds, keeping independent time and space bounds under a validity guard.
* `Cslib.Complexity.le_expLeafTime`: monotonicity of `expLeafTime` in clause count and length.
* `Cslib.Complexity.search_exp_time_bound`: combining polynomial overheads, `O(2 ^ (N / M))` rounds,
  and `expLeafTime` into `C₀ * (2 ^ ((1 / M + k * δ) * N) * (size + 1) ^ E)`.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Per-step resource bound of a stack search step with a leaf oracle: a degree-`d` polynomial in
the encoded state length, plus (when not `done` and at a leaf `isLeaf`) the oracle's resource `v`
on `top x` and a degree-`d` polynomial in the combined lengths of the encoded state and oracle
answer `g (top x)`. Exposed so callers matching `exists_computableInO_searchStep` see the
underlying formula definitionally. -/
@[expose] def searchStepCost {σ ν γ : Type} (encS : σ ↪ List Bool) (encG : γ ↪ List Bool)
    (done isLeaf : σ → Bool) (top : σ → ν) (g : ν → γ) (d : ℕ) (v : ν → ℕ) (x : σ) : ℕ :=
  ((encS x).length + 1) ^ d +
    if done x = false ∧ isLeaf x = true then
      v (top x) + ((encS x).length + (encG (g (top x))).length + 1) ^ d
    else 0

/-- **The time and space of one search step.** A step that keeps a finished state (`done`),
records the oracle's answer `g (top x)` on a leaf (`isLeaf`) and otherwise expands the state
(`expand`) runs within `searchStepCost`: a polynomial in the encoded state, plus, on leaf steps
only, the time (respectively space) of `g` on `top x` and a polynomial in the encoded state and
answer. -/
theorem exists_computableInO_searchStep {σ ν γ : Type} {encS : σ ↪ List Bool}
    {encN : ν ↪ List Bool} {encG : γ ↪ List Bool} {done isLeaf : σ → Bool} {top : σ → ν}
    {expand : σ → σ} {record : σ × γ → σ} {g : ν → γ} {t s : ν → ℕ}
    (hdone : ComputableInPolyTime done encS encBool)
    (hleaf : ComputableInPolyTime isLeaf encS encBool)
    (htop : ComputableInPolyTime top encS encN)
    (hexpand : ComputableInPolyTime expand encS encS)
    (hrecord : ComputableInPolyTime record (encProd encS encG) encS)
    (hg : ComputableInOWithOutput g encN encG t s) :
    ∃ d, ComputableInOWithOutput
      (fun x => if done x then x else if isLeaf x then record (x, g (top x)) else expand x)
      encS encS
      (searchStepCost encS encG done isLeaf top g d t)
      (searchStepCost encS encG done isLeaf top g d s) := by
  -- every polynomial-time part runs within one common degree `D`
  obtain ⟨dE, eE, hE⟩ := hdone.exists_degree
  obtain ⟨dI, eI, hI⟩ := (ComputableInPolyTime.id' (encIn := encS)).exists_degree
  obtain ⟨dL, eL, hL⟩ := hleaf.exists_degree
  obtain ⟨dT, eT, hT⟩ := htop.exists_degree
  obtain ⟨dX, eX, hX⟩ := hexpand.exists_degree
  obtain ⟨dR, eR, hR⟩ := hrecord.exists_degree
  set D := dE + dI + dL + dT + dX + dR + 1
  have hE' := (hE.mono (d' := D) (e' := eE) (by omega) le_rfl).inO
  have hI' := (hI.mono (d' := D) (e' := eI) (by omega) le_rfl).inO
  have hL' := (hL.mono (d' := D) (e' := eL) (by omega) le_rfl).inO
  have hT' := (hT.mono (d' := D) (e' := eT) (by omega) le_rfl).inO
  have hX' := (hX.mono (d' := D) (e' := eX) (by omega) le_rfl).inO
  have hR' := (hR.mono (d' := D) (e' := eR) (by omega) le_rfl).inO
  have h := hE'.ite hI' (hL'.ite (hR'.comp (hI'.prod (hg.comp hT'))) hX')
  -- the recorded pair costs at most `4 ^ D` times the stated polynomial in state and answer
  have hpair_le (x : σ) (c : γ) :
      ((encProd encS encG (x, c)).length + 1) ^ D ≤
        4 ^ D * ((encS x).length + (encG c).length + 1) ^ D := by
    rw [← mul_pow]
    refine Nat.pow_le_pow_left ?_ D
    enc_len
  refine ⟨D, h.mono (4 ^ D + 5) (fun x => ?_) (fun x => ?_)⟩ <;>
  · simp only [Function.comp_apply, searchStepCost]
    have hp := hpair_le x (g (top x))
    have h4D : 1 ≤ 4 ^ D := Nat.one_le_pow _ _ (by decide)
    have := Nat.le_mul_of_pos_left (((encS x).length + 1) ^ D) h4D
    have := Nat.le_mul_of_pos_left (t (top x)) h4D
    have := Nat.le_mul_of_pos_left (s (top x)) h4D
    cases done x <;> cases isLeaf x <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, and_true, and_false,
        Bool.true_eq_false, Nat.add_mul, Nat.mul_add] <;> omega

/-- Pointwise bound on `searchStepCost` when the encoded state and (at active leaf steps) the
encoded oracle output both fit in `L` bits and the oracle resource is at most `V`. -/
theorem searchStepCost_le {σ ν γ : Type} {encS : σ ↪ List Bool} {encG : γ ↪ List Bool}
    {done isLeaf : σ → Bool} {top : σ → ν} {g : ν → γ} {d : ℕ} {v : ν → ℕ}
    {x : σ} {L V : ℕ}
    (hS : (encS x).length ≤ L)
    (hg : done x = false ∧ isLeaf x = true → (encG (g (top x))).length ≤ L)
    (hv : done x = false ∧ isLeaf x = true → v (top x) ≤ V) :
    searchStepCost encS encG done isLeaf top g d v x ≤ 2 * (2 * L + 1) ^ d + V := by
  unfold searchStepCost
  have hp₁ : ((encS x).length + 1) ^ d ≤ (2 * L + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  split_ifs with hc
  · have := hg hc
    have := hv hc
    have hp₂ : ((encS x).length + (encG (g (top x))).length + 1) ^ d ≤ (2 * L + 1) ^ d :=
      Nat.pow_le_pow_left (by omega) d
    omega
  · omega

/-- **Resources of iterating a stack search step.** Given polynomial-time `rounds` and `init` and
a step machine bounded by `searchStepCost`, iterating `step` for `rounds x` rounds builds a total
machine whose time and workspace satisfy the per-round and workspace envelopes on every input
satisfying `Valid x` (take `Valid := fun _ => True` for unconditional bounds). -/
theorem exists_computableInO_searchIterate
    {α σ ν γ : Type}
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encG : γ ↪ List Bool}
    {rounds : α → ℕ} {init : α → σ} {step : σ → σ}
    {done isLeaf : σ → Bool} {top : σ → ν} {g : ν → γ} {d : ℕ}
    {t s : ν → ℕ} {Valid : α → Prop} {B R Q : α → ℕ}
    (hrounds : ComputableInPolyTime rounds encA encNat)
    (hinit : ComputableInPolyTime init encA encS)
    (hstep : ComputableInOWithOutput step encS encS
      (searchStepCost encS encG done isLeaf top g d t)
      (searchStepCost encS encG done isLeaf top g d s))
    (hstate : ∀ x, Valid x → ∀ i ≤ rounds x, (encS (step^[i] (init x))).length ≤ B x)
    (hg : ∀ x, Valid x → ∀ i ≤ rounds x,
      let st := step^[i] (init x)
      done st = false ∧ isLeaf st = true → (encG (g (top st))).length ≤ B x)
    (ht : ∀ x, Valid x → ∀ i ≤ rounds x,
      let st := step^[i] (init x)
      done st = false ∧ isLeaf st = true → t (top st) ≤ R x)
    (hs : ∀ x, Valid x → ∀ i ≤ rounds x,
      let st := step^[i] (init x)
      done st = false ∧ isLeaf st = true → s (top st) ≤ Q x) :
    ∃ dn di, ∃ T S : α → ℕ,
      ComputableInOWithOutput (fun x => step^[rounds x] (init x)) encA encS T S ∧
      (∀ x, Valid x → T x ≤ ((encA x).length + 1) ^ dn + ((encA x).length + 1) ^ di +
        (rounds x + 1) * ((2 * (2 * B x + 1) ^ d + B x +
          ((encNat (rounds x)).length + 1) ^ 2) + R x)) ∧
      (∀ x, Valid x → S x ≤ ((encA x).length + 1) ^ dn + ((encA x).length + 1) ^ di +
        (2 * (2 * B x + 1) ^ d + Q x) + B x + (encNat (rounds x)).length) := by
  obtain ⟨dn, _, hn⟩ := hrounds.exists_degree
  obtain ⟨di, _, hi⟩ := hinit.exists_degree
  by_cases hα : Nonempty α
  · let : Inhabited σ := ⟨init (Classical.choice hα)⟩
    let run (x : α) (i : ℕ) := step^[i] (init x)
    let cost (v : ν → ℕ) (x : α) (i : ℕ) := searchStepCost encS encG done isLeaf top g d v (run x i)
    let maxCost (v : ν → ℕ) (x : α) := (Finset.Iic (rounds x)).sup (cost v x)
    let maxLen (x : α) := (Finset.Iic (rounds x)).sup fun i => (encS (run x i)).length
    have hloop := ComputableInOWithOutput.iterate hn.inO hi.inO hstep
      (R := maxCost t) (Q := maxCost s) (B := maxLen)
      (fun x i hi => Finset.le_sup (f := cost t x) (Finset.mem_Iic.mpr hi))
      (fun x i hi => Finset.le_sup (f := cost s x) (Finset.mem_Iic.mpr hi))
      (fun x i hi => Finset.le_sup (f := fun j => (encS (run x j)).length) (Finset.mem_Iic.mpr hi))
    have hmaxLen (x : α) (hx : Valid x) : maxLen x ≤ B x :=
      Finset.sup_le fun i hi => hstate x hx i (Finset.mem_Iic.mp hi)
    have hmaxCost (v : ν → ℕ) (V : α → ℕ)
        (hv : ∀ x, Valid x → ∀ i ≤ rounds x,
          let st := run x i
          done st = false ∧ isLeaf st = true → v (top st) ≤ V x)
        (x : α) (hx : Valid x) : maxCost v x ≤ 2 * (2 * B x + 1) ^ d + V x :=
      Finset.sup_le fun i hi =>
        have hi' := Finset.mem_Iic.mp hi
        searchStepCost_le (hstate x hx i hi') (hg x hx i hi') (hv x hx i hi')
    refine ⟨dn, di, _, _, hloop, fun x hx => ?_, fun x hx => ?_⟩
    · have h1 := hmaxCost t R ht x hx
      have h2 := hmaxLen x hx
      refine Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _
      omega
    · have h1 := hmaxCost s Q hs x hx
      have h2 := hmaxLen x hx
      omega
  · refine ⟨dn, di, _, _, hi.inO.of_enc_eq fun x => (hα ⟨x⟩).elim,
      fun x _ => (hα ⟨x⟩).elim, fun x _ => (hα ⟨x⟩).elim⟩

/-- Natural-number ceiling bound for an exponential-times-polynomial leaf runtime
`c * (2 ^ (δ * m) * (len + 1) ^ e) + c` evaluated at parameter `m ≤ mBound` and encoded length
`len ≤ nodeB`. -/
noncomputable def expLeafTime (δ : ℝ) (c e mBound nodeB : ℕ) : ℕ :=
  ⌈(c : ℝ) * (2 ^ (δ * (mBound : ℝ)) * ((nodeB : ℝ) + 1) ^ e) + c⌉₊

/-- Monotonicity of `expLeafTime`: a leaf runtime bounded by
`c * (2 ^ (δ * m) * (len + 1) ^ e) + c` with `m ≤ mBound`, `len ≤ nodeB`, and `0 ≤ δ` is at most
`expLeafTime δ c e mBound nodeB`. -/
theorem le_expLeafTime {δ : ℝ} (hδ : 0 ≤ δ) {c e t m mBound len nodeB : ℕ}
    (ht : (t : ℝ) ≤ c * (2 ^ (δ * m) * ((len : ℝ) + 1) ^ e) + c)
    (hm : m ≤ mBound) (hlen : len ≤ nodeB) :
    t ≤ expLeafTime δ c e mBound nodeB := by
  have h₁ : (2 : ℝ) ^ (δ * m) ≤ 2 ^ (δ * mBound) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) hδ)
  have h₂ : ((len : ℝ) + 1) ^ e ≤ ((nodeB : ℝ) + 1) ^ e := by gcongr
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
  exact Nat.cast_le.mp ((ht.trans (add_le_add h₄ le_rfl)).trans (Nat.le_ceil _))

/-- **Exponential search time envelope.** If the startup overhead `A`, per-round overhead `B`, and
leaf encoding-length bound `nodeB` are polynomially bounded in `size`, and the round count `R`
satisfies `R x ≤ cR * 2 ^ (N x / M)`, then running `R x` rounds with leaf time
`expLeafTime δ c e (k * N x + 1) (nodeB x)` (for `0 ≤ δ`) has total time bounded by
`C₀ * (2 ^ ((1 / M + k * δ) * N x) * (size x + 1) ^ E)`. -/
theorem search_exp_time_bound {α : Type*} {size N A B nodeB R : α → ℕ}
    {M k cR c e : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hA : PolyBounded size A) (hB : PolyBounded size B) (hnode : PolyBounded size nodeB)
    (hR : ∀ x, R x ≤ cR * 2 ^ (N x / M)) :
    ∃ C₀ E : ℕ, ∀ x,
      ((A x + R x * (B x + expLeafTime δ c e (k * N x + 1) (nodeB x)) : ℕ) : ℝ) ≤
        C₀ * ((2 : ℝ) ^ ((1 / (M : ℝ) + k * δ) * N x) * ((size x : ℝ) + 1) ^ E) := by
  have hpoly : PolyBounded size fun x => A x + B x + (nodeB x + 1) ^ e := by growth_poly
  obtain ⟨Cp, E, hCp⟩ := hpoly.exists_le
  refine ⟨⌈(Cp + cR * (Cp + c * 2 ^ δ * Cp + (c + 1)) : ℝ)⌉₊, E, fun x => ?_⟩
  have hP := hCp x
  have hAx : (A x : ℝ) ≤ Cp * ((size x : ℝ) + 1) ^ E := by
    exact_mod_cast (by omega : A x ≤ Cp * (size x + 1) ^ E)
  have hBx : (B x : ℝ) ≤ Cp * ((size x : ℝ) + 1) ^ E := by
    exact_mod_cast (by omega : B x ≤ Cp * (size x + 1) ^ E)
  have hnd : ((nodeB x : ℝ) + 1) ^ e ≤ Cp * ((size x : ℝ) + 1) ^ E := by
    exact_mod_cast (by omega : (nodeB x + 1) ^ e ≤ Cp * (size x + 1) ^ E)
  set X : ℝ := 2 ^ ((1 / (M : ℝ)) * N x)
  set Y : ℝ := 2 ^ ((k * δ) * N x)
  set P : ℝ := ((size x : ℝ) + 1) ^ E
  have hX : 1 ≤ X := Real.one_le_rpow (by norm_num) (by positivity)
  have hY : 1 ≤ Y := Real.one_le_rpow (by norm_num) (by positivity)
  have hP₁ : 1 ≤ P := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hRx : (R x : ℝ) ≤ cR * X := by
    have h₁ : ((2 ^ (N x / M) : ℕ) : ℝ) ≤ X := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((one_div_mul_eq_div (M : ℝ) (N x)).symm ▸ Nat.cast_div_le)
    exact (Nat.cast_le.mpr (hR x)).trans
      (by simpa only [Nat.cast_mul] using mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg cR))
  have hleaf : (expLeafTime δ c e (k * N x + 1) (nodeB x) : ℝ) ≤
      c * 2 ^ δ * Cp * Y * P + (c + 1) := by
    have hexp : (2 : ℝ) ^ (δ * ((k * N x + 1 : ℕ) : ℝ)) = 2 ^ δ * Y := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    have hceil := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤
      c * (2 ^ (δ * ((k * N x + 1 : ℕ) : ℝ)) * ((nodeB x : ℝ) + 1) ^ e) + c)).le
    have hmul := mul_le_mul_of_nonneg_left hnd (by positivity : (0 : ℝ) ≤ c * (2 ^ δ * Y))
    unfold expLeafTime
    rw [hexp] at hceil ⊢
    linarith
  have hround : (B x : ℝ) + expLeafTime δ c e (k * N x + 1) (nodeB x) ≤
      (Cp + c * 2 ^ δ * Cp + (c + 1)) * (Y * P) := by
    nlinarith [one_le_mul_of_one_le_of_one_le hY hP₁]
  have hrounds := mul_le_mul hRx hround (by positivity) (by positivity)
  have hXY : (2 : ℝ) ^ ((1 / (M : ℝ) + k * δ) * N x) = X * Y := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [hXY]
  push_cast
  refine (?_ : _ ≤ (Cp + cR * (Cp + c * 2 ^ δ * Cp + (c + 1)) : ℝ) * (X * Y * P)).trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  nlinarith [one_le_mul_of_one_le_of_one_le hX hY]

end Cslib.Complexity
