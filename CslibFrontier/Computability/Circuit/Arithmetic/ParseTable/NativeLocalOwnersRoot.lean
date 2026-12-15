/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalOwners
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalOwnerPlan
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Root-encoded clocks and binary witness caps for local jobs

Passing a local clock `m` in unary makes every local job at least `m` bits long, which exceeds
the per-vertex budget `2 ^ low ≈ m ^ (1 / 20)` once summed over all terminal vertices. Likewise,
passing the padded witness width `cap` in unary blows the per-vertex budget.

Instead, a local job carries:

* a small unary fuel `root` (for instance `⌈m ^ (1 / 40)⌉₊`, of length
  `O(m ^ (1 / 40)) ≪ m ^ (1 / 20)`),
* the exact clock `clock` in binary (`O(log m)` bits), and
* the exact witness cap `cap` in binary (`O(log m)` bits).

Inside the private polynomial-time processor, `cappedValue k root x := min (root ^ k) x` lifts a
binary number `x` to unary in polynomial time in `root`, agreeing with `x` whenever `x ≤ root ^ k`.
With `k = 40` for `clock` and `k = 10` for `cap`, `ownerVerdictRoot` and the root-capped recipe
verdict agree identically with `ownerVerdict` and `recipeVerdict` while keeping the job encoding
length `O(m ^ (1 / 40))`.

## Main definitions

* `Recipe.cappedValue`: cap a binary natural by `root ^ k`.
* `Recipe.ownerVerdictRoot`: `ownerVerdict` at clock `cappedValue 40 root clock`.
* `Recipe.clockRoot`: `⌈(m : ℝ) ^ (1 / 40 : ℝ)⌉₊`.

## Main results

* `Recipe.cappedValue_eq`, `Recipe.cappedValue_polyTime`: exactness and polynomial-time unary
  output of `cappedValue`.
* `Recipe.ownerVerdictRoot_eq`, `Recipe.ownerVerdictRoot_polyTime`: exact agreement with
  `ownerVerdict` and polynomial-time evaluation in binary `clock` and unary `root`.
* `Recipe.computableInPolyTime_recipeVerdict_ownerRoot`: polynomial-time recipe verdict with
  binary `cap`, binary `clock`, and unary `root`.
* `Recipe.le_clockRoot_pow`, `Recipe.clockRoot_le`: `m ≤ (clockRoot m) ^ 40` and
  `(clockRoot m : ℝ) ≤ (m : ℝ) ^ (1 / 40 : ℝ) + 1`.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Universal Real

/-- Cap a natural `x` by `root ^ k`. When `root` is encoded in unary and `x` in binary, this
computes `min (root ^ k) x` in unary in polynomial time. -/
def cappedValue (k root x : ℕ) : ℕ :=
  min (root ^ k) x

/-- When `x ≤ root ^ k`, `cappedValue k root x` recovers `x` exactly. -/
theorem cappedValue_eq {k root x : ℕ} (h : x ≤ root ^ k) : cappedValue k root x = x :=
  min_eq_right h

/-- `cappedValue k root x` is polynomial-time from unary `root` and binary `x` to unary. -/
theorem cappedValue_polyTime {γ : Type} {encIn : γ ↪ List Bool} (k : ℕ)
    {root x : γ → ℕ} (hroot : ComputableInPolyTime root encIn encUnary)
    (hx : ComputableInPolyTime x encIn encNat) :
    ComputableInPolyTime (fun a => cappedValue k (root a) (x a)) encIn encUnary :=
  binary_min_unary' ((unary_pow k).comp hroot) hx

/-- **Root-clock owner verdict**: run `ownerVerdict` at clock `min (root ^ 40) clock`. -/
def ownerVerdictRoot (bucket relay : Desc) (clock root : ℕ) (plan : List OwnerTemplate)
    (env : Env) : Bool :=
  ownerVerdict bucket relay (cappedValue 40 root clock) plan env

/-- When `clock ≤ root ^ 40`, `ownerVerdictRoot` is identical to `ownerVerdict`. -/
theorem ownerVerdictRoot_eq (bucket relay : Desc) {clock root : ℕ} (h : clock ≤ root ^ 40)
    (plan : List OwnerTemplate) (env : Env) :
    ownerVerdictRoot bucket relay clock root plan env =
      ownerVerdict bucket relay clock plan env := by
  unfold ownerVerdictRoot
  rw [cappedValue_eq h]

/-- The root-clock owner verdict of computed binary clock, unary root, plan and environment. -/
theorem ownerVerdictRoot_polyTime (bucket relay : Desc) {γ : Type} {encIn : γ ↪ List Bool}
    {clock root : γ → ℕ} {plan : γ → List OwnerTemplate} {env : γ → Env}
    (hclock : ComputableInPolyTime clock encIn encNat)
    (hroot : ComputableInPolyTime root encIn encUnary)
    (hplan : ComputableInPolyTime plan encIn (encList eOwnerTemplate))
    (henv : ComputableInPolyTime env encIn encEnv) :
    ComputableInPolyTime
      (fun x => ownerVerdictRoot bucket relay (clock x) (root x) (plan x) (env x))
      encIn encBool :=
  ownerVerdict_polyTime bucket relay (cappedValue_polyTime 40 hroot hclock) hplan henv

/-- **The root-clock owner verdict is polynomial-time** in the binary clock, unary root,
owner plan and environment. -/
theorem computableInPolyTime_ownerVerdictRoot (bucket relay : Desc) :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List OwnerTemplate) × Env =>
        ownerVerdictRoot bucket relay p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encNat encUnary) (encList eOwnerTemplate)) encEnv) encBool := by
  have h1 := fst (encProd (encProd encNat encUnary) (encList eOwnerTemplate)) encEnv
  exact ownerVerdictRoot_polyTime bucket relay h1.fst'.fst' h1.fst'.snd' h1.snd' (snd _ _)

/-- **The recipe verdict with root-clock owner checks and binary witness cap is polynomial-time**,
using a single unary root `root` (of length `O(m ^ (1 / 40))`) for both the clock (`root ^ 40`)
and the witness cap (`root ^ 10`). -/
theorem computableInPolyTime_recipeVerdict_ownerRoot (bucket relay : Desc) :
    ComputableInPolyTime
      (fun p : ((LocalRecipe × List ℕ × List Bool) × ((ℕ × ℕ × ℕ) × List OwnerTemplate)) ×
          List Bool =>
        recipeVerdict p.1.1.1
          (ownerVerdictRoot bucket relay p.1.2.1.1 p.1.2.1.2.1 p.1.2.2)
          (cappedValue 10 p.1.2.1.2.1 p.1.2.1.2.2)
          p.1.1.2.1 p.1.1.2.2 p.2)
      (encProd
        (encProd (encProd eLocalRecipe (encProd (encList encNat) encBits))
          (encProd (encProd encNat (encProd encUnary encNat)) (encList eOwnerTemplate)))
        encBits) encBool := by
  let encJob := encProd eLocalRecipe (encProd (encList encNat) encBits)
  let encOwner := encProd (encProd encNat (encProd encUnary encNat)) (encList eOwnerTemplate)
  have hpair := fst (encProd encJob encOwner) encBits
  have hjob := hpair.fst'
  have howner := hpair.snd'
  have hword := snd (encProd encJob encOwner) encBits
  have hR := hjob.fst'
  have hrec := hjob.snd'.snd'
  have hclock := howner.fst'.fst'
  have hroot := howner.fst'.snd'.fst'
  have hcapBin := howner.fst'.snd'.snd'
  refine recipeVerdict_polyTime hR (cappedValue_polyTime 10 hroot hcapBin)
    hjob.snd'.fst' hrec hword ?_
  exact ownerVerdictRoot_polyTime bucket relay hclock hroot howner.snd'
    ((bitsTakeWithInput hword (LocalRecipe.hidden_polyTime hR)).prod hrec)

/-- The canonical 40th-root unary fuel for a local clock `m`. -/
noncomputable def clockRoot (m : ℕ) : ℕ :=
  ⌈(m : ℝ) ^ (1 / 40 : ℝ)⌉₊

/-- `m ≤ (clockRoot m) ^ 40` for every natural `m`. -/
theorem le_clockRoot_pow (m : ℕ) : m ≤ clockRoot m ^ 40 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (m : ℝ) ^ (1 / 40 : ℝ) ≤ (clockRoot m : ℝ) := Nat.le_ceil _
  have h2 : ((m : ℝ) ^ (1 / 40 : ℝ)) ^ (40 : ℕ) ≤ (clockRoot m : ℝ) ^ (40 : ℕ) :=
    pow_le_pow_left₀ (by positivity) h1 40
  have h3 : ((m : ℝ) ^ (1 / 40 : ℝ)) ^ (40 : ℕ) = (m : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
    norm_num
  rw [h3] at h2
  exact_mod_cast h2

/-- `(clockRoot m : ℝ) ≤ m ^ (1 / 40) + 1` for every natural `m`. -/
theorem clockRoot_le (m : ℕ) : (clockRoot m : ℝ) ≤ (m : ℝ) ^ (1 / 40 : ℝ) + 1 :=
  (Nat.ceil_lt_add_one (by positivity)).le

/-- Any `cap ≤ m ^ (1 / 4)` fits below `(clockRoot m) ^ 10`. -/
theorem le_clockRoot_pow_ten {m cap : ℕ} (h : (cap : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ)) :
    cap ≤ clockRoot m ^ 10 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 : (m : ℝ) ^ (1 / 40 : ℝ) ≤ (clockRoot m : ℝ) := Nat.le_ceil _
  have h2 : ((m : ℝ) ^ (1 / 40 : ℝ)) ^ (10 : ℕ) ≤ (clockRoot m : ℝ) ^ (10 : ℕ) :=
    pow_le_pow_left₀ (by positivity) h1 10
  have h3 : ((m : ℝ) ^ (1 / 40 : ℝ)) ^ (10 : ℕ) = (m : ℝ) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm]
    norm_num
  rw [h3] at h2
  exact_mod_cast h.trans h2

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe

end
