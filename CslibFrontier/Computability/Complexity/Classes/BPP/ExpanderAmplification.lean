/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.BPP.Amplification
public import CslibFrontier.Computability.Complexity.Classes.RP
public import CslibFrontier.Foundations.Combinatorics.Expander.ShearTranslation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Combinatorics.Expander.Chernoff
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Randomness-efficient error amplification for `BPP`, `PromiseBPP`, and `RP`

Naive independent-trial error reduction
(`CslibFrontier.Computability.Complexity.Classes.BPP.Amplification` and
`CslibFrontier.Computability.Complexity.Classes.RP`) amplifies error to `2 ^ (-q(n))` using
`12 * q(n) * p(n)` or `q(n) * p(n)` random bits, incurring a multiplicative blowup in the base
randomness `p(n)`. Following Ajtai, Komlós, and Szemerédi [AjtaiKomlosSzemeredi1987] for one-sided
expander-walk hitting (`RP`/`PromiseRP`) and Cohen and Wigderson [CohenWigderson1989], Impagliazzo
and Zuckerman [ImpagliazzoZuckerman1989], and Gillman [Gillman1998] for two-sided expander-walk
Chernoff amplification (`BPP`/`PromiseBPP`) (see also [AroraBarak09] and
[HooryLinialWigderson2006]), this module replaces independent blocks with a random walk on the
explicit `16`-regular lazy shear-translation expander
`(Cslib.RotationMap.shearTranslation (2 ^ h)).lazy` on `ZMod (2 ^ h) × ZMod (2 ^ h)`, reducing the
randomness requirement to an **additive** `p(n) + O(q(n))` bits.

## Zero-bias binary walk layout

Given `m = p(n)` base coin bits, let `h = (m + 1) / 2` so `m ≤ 2 * h ≤ m + 1`.
* Each vertex `(x, y) ∈ ZMod (2 ^ h) × ZMod (2 ^ h)` encodes as `2 * h` bits via little-endian
  `h`-bit words (`Cslib.BitString.lowBits h x.val ++ Cslib.BitString.lowBits h y.val`), and taking
  the `m`-bit prefix maps vertices onto `BitString m` either `1`-to-`1` (`m` even) or `2`-to-`1`
  (`m` odd), preserving acceptance density identically with zero modulo bias.
* Each of the `16 = 2 ^ 4` neighbors of `(shearTranslation (2 ^ h)).lazy` is indexed bijectively by
  `4` random bits (`Cslib.RotationMap.lazyShearEdgeEquiv`), and each step on
  `ZMod (2 ^ h) × ZMod (2 ^ h)` is computed via division-free modular addition, subtraction,
  increment, and decrement (`Cslib.Complexity.shearStepNat`), certified in polynomial time on
  native `MultiTapeTM`.
* A `t`-step walk consumes `2 * h + 4 * t ≤ p(n) + 1 + 4 * t` random bits and evaluates the base
  verifier on all `t + 1` visited vertices in one bounded-state fold
  (`Cslib.Complexity.expanderWalkAcceptCount`).

## Main definitions

* `Cslib.Complexity.expanderRpStepFactor`, `Cslib.Complexity.expanderBppStepFactor`: explicit walk
  step factors derived from `spectralExpansion_lazy_shearTranslation_le` (`λ ≤ 1 - 1 / 8192`).
* `Cslib.Complexity.shearStepNat`: division-free bit-level transition on `ZMod M × ZMod M`.
* `Cslib.Complexity.expanderWalkAcceptCount`: number of accepting vertices along the `t`-step walk.
* `Cslib.Complexity.expanderWalkAny`: one-sided disjunction along the expander walk.
* `Cslib.Complexity.expanderWalkMajority`: strict majority vote along the expander walk.

## Main results

* `Cslib.Complexity.shearStepNat_eq`: exact step agreement with `(shearTranslation (2 ^ h)).lazy`.
* `Cslib.Complexity.computableInPolyTime_expanderWalkAcceptCount`,
  `Cslib.Complexity.computableInPolyTime_expanderWalkAny`,
  `Cslib.Complexity.computableInPolyTime_expanderWalkMajority`: native `MultiTapeTM` polynomial-time
  certificates.
* `Cslib.Complexity.PromiseProblem.SolvesWithOneSidedError.expanderWalk`,
  `Cslib.Complexity.mem_PromiseRP_iff_exists_additiveRandomness`,
  `Cslib.Complexity.mem_RP_iff_exists_additiveRandomness`: AKS / Impagliazzo–Zuckerman
  additive-randomness one-sided error reduction for `PromiseRP` and `RP`.
* `Cslib.Complexity.BoundedErrorAt.expanderWalk`,
  `Cslib.Complexity.PromiseProblem.SolvesWithBoundedError.expanderWalk`,
  `Cslib.Complexity.mem_PromiseBPP_iff_exists_additiveRandomness`,
  `Cslib.Complexity.mem_BPP_iff_exists_additiveRandomness`: Cohen–Wigderson /
  Impagliazzo–Zuckerman / Gillman additive-randomness error reduction for `PromiseBPP` and `BPP`.

## References

* [M. Ajtai, J. Komlós, E. Szemerédi, *Deterministic Simulation in LOGSPACE*,
  STOC 1987][AjtaiKomlosSzemeredi1987]
* [A. Cohen, A. Wigderson, *Dispersers, Deterministic Amplification, and Weak Random Sources*,
  FOCS 1989][CohenWigderson1989]
* [R. Impagliazzo, D. Zuckerman, *How to Recycle Random Bits*, FOCS 1989][ImpagliazzoZuckerman1989]
* [D. Gillman, *A Chernoff Bound for Random Walks on Expander Graphs*,
  SIAM J. Comput. 1998][Gillman1998]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
* [O. Goldreich, *On promise problems: a survey*][Goldreich2006]
-/

public section

namespace Cslib.Complexity

open Finset Cslib.RotationMap Turing.MultiTapeTM

/-- Walk steps per unit of one-sided error exponent: with lazy shear-translation spectral gap
`1 - λ ≥ 1 / 8192` and yes-density `≥ 1 / 2`, taking `16384 * q(n)` walk steps makes the hitting
failure probability at most `(1 - 1 / 16384) ^ (16384 * q(n)) ≤ exp (-q(n)) ≤ 2 ^ (-q(n))`. -/
@[expose] def expanderRpStepFactor : ℕ := 16384

/-- Walk steps per unit of `q(n) + 1` for two-sided error reduction: with `1 - λ ≥ 1 / 8192`,
deviation `δ = 1 / 8 < 1 / 6`, and denominator `36` in the expander Chernoff bound
(`Cslib.RotationMap.dens_filter_abs_visitCount_div_sub_dens_gt_le`), taking
`8192 * 64 * 36 * (q(n) + 1)` walk steps gives error at most
`2 * exp (-(q(n) + 1)) ≤ 2 ^ (-q(n))`. -/
@[expose] def expanderBppStepFactor : ℕ := 18874368

/-! ### Division-free transition on `ZMod (2 ^ h) × ZMod (2 ^ h)` -/

private def addMod (M x y : ℕ) : ℕ :=
  if x + y < M then x + y else x + y - M

private def subMod (M x y : ℕ) : ℕ :=
  if x < y then x + M - y else x - y

private def incMod (M x : ℕ) : ℕ :=
  if x + 1 < M then x + 1 else 0

private def decMod (M x : ℕ) : ℕ :=
  if 0 < x then x - 1 else M - 1

/-- Division-free single step of `(shearTranslation M).lazy` on canonical representatives
`(x, y) ∈ {0, …, M - 1}²`, reading the `4`-bit edge label from `e` (defaulting missing bits to
`false`). -/
@[expose] def shearStepNat (M : ℕ) (v : ℕ × ℕ) (e : List Bool) : ℕ × ℕ :=
  let (x, y) := v
  let b₀ := e.getD 0 false
  let b₁ := e.getD 1 false
  let b₂ := e.getD 2 false
  let b₃ := e.getD 3 false
  if b₀ then (x, y)
  else if !b₂ then
    if !b₃ then
      if !b₁ then (if x + y < M then x + y else x + y - M, y)
      else (if x < y then x + M - y else x - y, y)
    else
      if !b₁ then (x, if y + x < M then y + x else y + x - M)
      else (x, if y < x then y + M - x else y - x)
  else
    if !b₃ then
      if !b₁ then (if x + 1 < M then x + 1 else 0, y)
      else (if 0 < x then x - 1 else M - 1, y)
    else
      if !b₁ then (x, if y + 1 < M then y + 1 else 0)
      else (x, if 0 < y then y - 1 else M - 1)

private theorem shearStepNat_eq_helpers (M : ℕ) (v : ℕ × ℕ) (e : List Bool) :
    shearStepNat M v e =
      let (x, y) := v
      let b₀ := e.getD 0 false
      let b₁ := e.getD 1 false
      let b₂ := e.getD 2 false
      let b₃ := e.getD 3 false
      if b₀ then (x, y)
      else if !b₂ then
        if !b₃ then
          if !b₁ then (addMod M x y, y) else (subMod M x y, y)
        else
          if !b₁ then (x, addMod M y x) else (x, subMod M y x)
      else
        if !b₃ then
          if !b₁ then (incMod M x, y) else (decMod M x, y)
        else
          if !b₁ then (x, incMod M y) else (x, decMod M y) :=
  rfl

private theorem addMod_lt {M x y : ℕ} (hx : x < M) (hy : y < M) : addMod M x y < M := by
  unfold addMod
  split <;> omega

private theorem subMod_lt {M x y : ℕ} (hx : x < M) (hy : y < M) : subMod M x y < M := by
  unfold subMod
  split <;> omega

private theorem incMod_lt {M x : ℕ} (hM : 0 < M) : incMod M x < M := by
  unfold incMod
  split <;> omega

private theorem decMod_lt {M x : ℕ} (hM : 0 < M) (hx : x < M) : decMod M x < M := by
  unfold decMod
  split <;> omega

private theorem shearStepNat_lt {M : ℕ} (hM : 0 < M) {v : ℕ × ℕ} (hv₁ : v.1 < M) (hv₂ : v.2 < M)
    (e : List Bool) :
    (shearStepNat M v e).1 < M ∧ (shearStepNat M v e).2 < M := by
  rw [shearStepNat_eq_helpers]
  rcases v with ⟨x, y⟩
  dsimp only
  split_ifs
  · exact ⟨hv₁, hv₂⟩
  · exact ⟨addMod_lt hv₁ hv₂, hv₂⟩
  · exact ⟨subMod_lt hv₁ hv₂, hv₂⟩
  · exact ⟨hv₁, addMod_lt hv₂ hv₁⟩
  · exact ⟨hv₁, subMod_lt hv₂ hv₁⟩
  · exact ⟨incMod_lt hM, hv₂⟩
  · exact ⟨decMod_lt hM hv₁, hv₂⟩
  · exact ⟨hv₁, incMod_lt hM⟩
  · exact ⟨hv₁, decMod_lt hM hv₂⟩

private theorem addMod_eq_val_add {n : ℕ} [NeZero n] (a b : ZMod n) :
    addMod n a.val b.val = (a + b).val := by
  have ha := a.val_lt
  have hb := b.val_lt
  rw [ZMod.val_add]
  unfold addMod
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem subMod_eq_val_sub {n : ℕ} [NeZero n] (a b : ZMod n) :
    subMod n a.val b.val = (a - b).val := by
  have ha := a.val_lt
  have hb := b.val_lt
  have hcast : ((subMod n a.val b.val : ℕ) : ZMod n) = a - b := by
    unfold subMod
    split
    · have hle : b.val ≤ a.val + n := by omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val]
    · rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast_of_lt (subMod_lt ha hb)]

private theorem incMod_eq_val_add_one {n : ℕ} [NeZero n] (a : ZMod n) :
    incMod n a.val = (a + 1).val := by
  have ha := a.val_lt
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hcast : ((incMod n a.val : ℕ) : ZMod n) = a + 1 := by
    unfold incMod
    split
    · rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    · have heq : a.val + 1 = n := by omega
      have h0 : ((a.val + 1 : ℕ) : ZMod n) = 0 := by rw [heq, ZMod.natCast_self]
      rw [Nat.cast_zero, ← h0, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast_of_lt (incMod_lt hpos)]

private theorem decMod_eq_val_sub_one {n : ℕ} [NeZero n] (a : ZMod n) :
    decMod n a.val = (a - 1).val := by
  have ha := a.val_lt
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hcast : ((decMod n a.val : ℕ) : ZMod n) = a - 1 := by
    unfold decMod
    split
    · rw [Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_zmod_val]
    · have ha0 : a.val = 0 := by omega
      have haZ : a = 0 := by rw [← ZMod.natCast_zmod_val a, ha0, Nat.cast_zero]
      rw [haZ, zero_sub, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [← hcast, ZMod.val_natCast_of_lt (decMod_lt hpos ha)]

/-- `shearStepNat` computes the exact canonical coordinates of a single neighbor step in
`(shearTranslation n).lazy` under the `4`-bit label encoding `lazyShearEdgeEquiv`. -/
theorem shearStepNat_eq (n : ℕ) [NeZero n] (v : ZMod n × ZMod n) (u : BitString 4) :
    shearStepNat n (v.1.val, v.2.val) (List.ofFn u) =
      (((shearTranslation n).lazy.neighbor v (lazyShearEdgeEquiv u)).1.val,
        ((shearTranslation n).lazy.neighbor v (lazyShearEdgeEquiv u)).2.val) := by
  rw [shearStepNat_eq_helpers]
  rcases v with ⟨x, y⟩
  have hg0 : (List.ofFn u).getD 0 false = u 0 := by simp
  have hg1 : (List.ofFn u).getD 1 false = u 1 := by simp
  have hg2 : (List.ofFn u).getD 2 false = u 2 := by simp
  have hg3 : (List.ofFn u).getD 3 false = u 3 := by simp
  dsimp only [lazyShearEdgeEquiv, Equiv.coe_fn_mk]
  rw [hg0, hg1, hg2, hg3]
  rcases Bool.eq_false_or_eq_true (u 0) with h0 | h0
  · simp only [h0, ↓reduceIte, neighbor_lazy_inr]
  · rcases Bool.eq_false_or_eq_true (u 2) with h2 | h2 <;>
      rcases Bool.eq_false_or_eq_true (u 3) with h3 | h3 <;>
      rcases Bool.eq_false_or_eq_true (u 1) with h1 | h1 <;>
      simp only [h0, h1, h2, h3, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        neighbor_lazy_inl, shearTranslation, neighbor_ofPerms_true, neighbor_ofPerms_false,
        shearTranslationMove, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons, Equiv.addRight_symm,
        Equiv.coe_addRight, shearFst_symm, shearFst_apply, shearSnd_symm, shearSnd_apply,
        Prod.neg_mk, Prod.mk_add_mk, neg_zero, add_zero, neg_mul, one_mul, ← sub_eq_add_neg,
        addMod_eq_val_add, subMod_eq_val_sub, incMod_eq_val_add_one, decMod_eq_val_sub_one]

/-! ### Bit-level vertex projection and expander-walk verifiers -/

private def vertexToCoins (m h : ℕ) (v : ℕ × ℕ) : List Bool :=
  (BitString.lowBits h v.1 ++ BitString.lowBits h v.2).take m

private def walkStep {α : Type} (V : α × List Bool → Bool) (par : (α × ℕ) × (ℕ × ℕ))
    (state : (ℕ × ℕ) × ℕ) (edge : List Bool) : (ℕ × ℕ) × ℕ :=
  let ((a, m), (h, M)) := par
  let (v, cnt) := state
  let v' := shearStepNat M v edge
  (v', cnt + (V (a, vertexToCoins m h v')).toNat)

/-- Number of accepting vertices along the `t(n)`-step lazy shear-translation walk of `V` on
`x = (a, r)`, where `n = (enc a).length`, `m = p(n)`, and `h = (m + 1) / 2`. The start vertex is
decoded from the first `2 * h` bits of `r` and the `t(n)` `4`-bit edge labels from `r.drop (2 * h)`;
all `t(n) + 1` visited vertices are evaluated by `V` on their `m`-bit projections. -/
def expanderWalkAcceptCount {α : Type} (enc : α ↪ List Bool) (t p : Polynomial ℕ)
    (V : α × List Bool → Bool) (x : α × List Bool) : ℕ :=
  let (a, r) := x
  let n := (enc a).length
  let m := p.eval n
  let h := (m + 1) / 2
  let M := 2 ^ h
  let v₀ := (BitString.binaryValue (BitString.listRow h 0 r).reverse,
    BitString.binaryValue (BitString.listRow h 1 r).reverse)
  let c₀ := (V (a, (BitString.lowBits h v₀.1 ++ BitString.lowBits h v₀.2).take m)).toNat
  let edges := BitString.listRows (t.eval n) 4 (r.drop (2 * h))
  let step := fun (state : (ℕ × ℕ) × ℕ) (edge : List Bool) =>
    let (v, cnt) := state
    let v' := shearStepNat M v edge
    (v', cnt + (V (a, (BitString.lowBits h v'.1 ++ BitString.lowBits h v'.2).take m)).toNat)
  (edges.foldl step (v₀, c₀)).2

/-- Disjunction of `V` over the `t(n) + 1` vertices of a `t(n)`-step walk on
`(shearTranslation (2 ^ ((p(n) + 1) / 2))).lazy`. -/
def expanderWalkAny {α : Type} (enc : α ↪ List Bool) (t p : Polynomial ℕ)
    (V : α × List Bool → Bool) (x : α × List Bool) : Bool :=
  decide (0 < expanderWalkAcceptCount enc t p V x)

/-- Strict majority of `V` over the `t(n) + 1` vertices of a `t(n)`-step walk on
`(shearTranslation (2 ^ ((p(n) + 1) / 2))).lazy`. -/
def expanderWalkMajority {α : Type} (enc : α ↪ List Bool) (t p : Polynomial ℕ)
    (V : α × List Bool → Bool) (x : α × List Bool) : Bool :=
  decide (t.eval (enc x.1).length + 1 < 2 * expanderWalkAcceptCount enc t p V x)

/-! ### Polynomial-time certificates on native `MultiTapeTM` -/

@[fun_prop]
private theorem computableInPolyTime_addMod {β : Type} {encIn : β ↪ List Bool}
    {fM fx fy : β → ℕ} (hM : ComputableInPolyTime fM encIn encNat)
    (hx : ComputableInPolyTime fx encIn encNat) (hy : ComputableInPolyTime fy encIn encNat) :
    ComputableInPolyTime (fun b => addMod (fM b) (fx b) (fy b)) encIn encNat := by
  polytime [addMod]

@[fun_prop]
private theorem computableInPolyTime_subMod {β : Type} {encIn : β ↪ List Bool}
    {fM fx fy : β → ℕ} (hM : ComputableInPolyTime fM encIn encNat)
    (hx : ComputableInPolyTime fx encIn encNat) (hy : ComputableInPolyTime fy encIn encNat) :
    ComputableInPolyTime (fun b => subMod (fM b) (fx b) (fy b)) encIn encNat := by
  polytime [subMod]

@[fun_prop]
private theorem computableInPolyTime_incMod {β : Type} {encIn : β ↪ List Bool}
    {fM fx : β → ℕ} (hM : ComputableInPolyTime fM encIn encNat)
    (hx : ComputableInPolyTime fx encIn encNat) :
    ComputableInPolyTime (fun b => incMod (fM b) (fx b)) encIn encNat := by
  polytime [incMod]

@[fun_prop]
private theorem computableInPolyTime_decMod {β : Type} {encIn : β ↪ List Bool}
    {fM fx : β → ℕ} (hM : ComputableInPolyTime fM encIn encNat)
    (hx : ComputableInPolyTime fx encIn encNat) :
    ComputableInPolyTime (fun b => decMod (fM b) (fx b)) encIn encNat := by
  polytime [decMod]

@[fun_prop]
private theorem computableInPolyTime_shearStepNat {β : Type} {encIn : β ↪ List Bool}
    {fM : β → ℕ} {fv : β → ℕ × ℕ} {fe : β → List Bool}
    (hM : ComputableInPolyTime fM encIn encNat)
    (hv : ComputableInPolyTime fv encIn (encProd encNat encNat))
    (he : ComputableInPolyTime fe encIn encBits) :
    ComputableInPolyTime (fun b => shearStepNat (fM b) (fv b) (fe b)) encIn
      (encProd encNat encNat) := by
  simp only [shearStepNat_eq_helpers]
  polytime

@[fun_prop]
private theorem computableInPolyTime_vertexToCoins {β : Type} {encIn : β ↪ List Bool}
    {fm fh : β → ℕ} {fv : β → ℕ × ℕ} (hm : ComputableInPolyTime fm encIn encUnary)
    (hh : ComputableInPolyTime fh encIn encUnary)
    (hv : ComputableInPolyTime fv encIn (encProd encNat encNat)) :
    ComputableInPolyTime (fun b => vertexToCoins (fm b) (fh b) (fv b)) encIn encBits := by
  polytime [vertexToCoins]

private theorem computableInPolyTime_walkStep {α : Type} {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool) :
    let encP := encProd (encProd enc encUnary) (encProd encUnary encNat)
    let encS := encProd (encProd encNat encNat) encUnary
    ComputableInPolyTime
      (fun q : (((α × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)) × List Bool =>
        let ((par, state), edge) := q; walkStep V par state edge)
      (encProd (encProd encP encS) encBits) encS := by
  intro encP encS
  polytime [walkStep]

private theorem foldl_walkStep_invariant {α : Type} (V : α × List Bool → Bool) (a : α)
    (m h : ℕ) (edges : List (List Bool)) (v : ℕ × ℕ) (c : ℕ)
    (hv₁ : v.1 < 2 ^ h) (hv₂ : v.2 < 2 ^ h) :
    let (v', c') := edges.foldl (walkStep V ((a, m), (h, 2 ^ h))) (v, c)
    v'.1 < 2 ^ h ∧ v'.2 < 2 ^ h ∧ c' ≤ c + edges.length := by
  induction edges generalizing v c with
  | nil => exact ⟨hv₁, hv₂, by simp⟩
  | cons edge rest ih =>
    have hstep := shearStepNat_lt (Nat.two_pow_pos h) hv₁ hv₂ edge
    have hbit : (V (a, vertexToCoins m h (shearStepNat (2 ^ h) v edge))).toNat ≤ 1 := by
      cases V (a, vertexToCoins m h (shearStepNat (2 ^ h) v edge)) <;> decide
    obtain ⟨hv1', hv2', hc'⟩ := ih (shearStepNat (2 ^ h) v edge)
      (c + (V (a, vertexToCoins m h (shearStepNat (2 ^ h) v edge))).toNat) hstep.1 hstep.2
    refine ⟨hv1', hv2', ?_⟩
    simpa only [List.foldl_cons, walkStep, List.length_cons] using
      hc'.trans (by omega :
        c + (V (a, vertexToCoins m h (shearStepNat (2 ^ h) v edge))).toNat + rest.length ≤
          c + (rest.length + 1))

private theorem binaryValue_listRow_reverse_lt (h i : ℕ) (r : List Bool) :
    BitString.binaryValue (BitString.listRow h i r).reverse < 2 ^ h := by
  have hlen : (BitString.listRow h i r).reverse.length = h := by simp
  simpa only [hlen] using BitString.binaryValue_lt_two_pow (BitString.listRow h i r).reverse

private theorem walkStep_foldl_enc_length_le {α : Type} (V : α × List Bool → Bool) (a : α)
    (m h tVal i : ℕ) (r : List Bool) :
    let encS := encProd (encProd encNat encNat) encUnary
    let v₀ := (BitString.binaryValue (BitString.listRow h 0 r).reverse,
      BitString.binaryValue (BitString.listRow h 1 r).reverse)
    let init := (v₀, (V (a, vertexToCoins m h v₀)).toNat)
    let edges := BitString.listRows tVal 4 (r.drop (2 * h))
    (encS ((edges.take i).foldl (walkStep V ((a, m), (h, 2 ^ h))) init)).length ≤
      6 * h + tVal + 4 := by
  intro encS v₀ init edges
  have hinv := foldl_walkStep_invariant V a m h (edges.take i) v₀ init.2
    (binaryValue_listRow_reverse_lt h 0 r) (binaryValue_listRow_reverse_lt h 1 r)
  rcases hst : (edges.take i).foldl (walkStep V ((a, m), (h, 2 ^ h))) init with ⟨⟨vx, vy⟩, vc⟩
  have hinv' : vx < 2 ^ h ∧ vy < 2 ^ h ∧ vc ≤ init.2 + (edges.take i).length := by
    simpa only [init, hst] using hinv
  obtain ⟨hv1', hv2', hc'⟩ := hinv'
  have hc0_le : init.2 ≤ 1 := by
    dsimp only [init]
    cases V (a, vertexToCoins m h v₀) <;> decide
  have hlen_take : (edges.take i).length ≤ tVal := by
    simp only [List.length_take, edges, BitString.length_listRows]
    exact Nat.min_le_right _ _
  have hsz1 := length_encNat_le_of_lt_two_pow hv1'
  have hsz2 := length_encNat_le_of_lt_two_pow hv2'
  have hcnt_le : vc ≤ tVal + 1 := hc'.trans (by omega)
  simp only [encS, length_encProd, encUnary_apply, List.length_replicate]
  omega

/-- Counting accepting vertices along an expander walk of polynomial length takes polynomial time
whenever the base verifier `V` does. -/
@[fun_prop]
theorem computableInPolyTime_expanderWalkAcceptCount {α : Type} {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    (t p : Polynomial ℕ) :
    ComputableInPolyTime (expanderWalkAcceptCount enc t p V) (encProd enc encBits) encUnary := by
  let encIn := encProd enc encBits
  let encP := encProd (encProd enc encUnary) (encProd encUnary encNat)
  let encS := encProd (encProd encNat encNat) encUnary
  let nFn (x : α × List Bool) : ℕ := (enc x.1).length
  let mFn (x : α × List Bool) : ℕ := p.eval (nFn x)
  let hFn (x : α × List Bool) : ℕ := (mFn x + 1) / 2
  let MFn (x : α × List Bool) : ℕ := 2 ^ hFn x
  let tFn (x : α × List Bool) : ℕ := t.eval (nFn x)
  let v0Fn (x : α × List Bool) : ℕ × ℕ :=
    (BitString.binaryValue (BitString.listRow (hFn x) 0 x.2).reverse,
      BitString.binaryValue (BitString.listRow (hFn x) 1 x.2).reverse)
  let edgesFn (x : α × List Bool) : List (List Bool) :=
    BitString.listRows (tFn x) 4 (x.2.drop (2 * hFn x))
  have hn : ComputableInPolyTime nFn encIn encUnary := by polytime
  have hm : ComputableInPolyTime mFn encIn encUnary := by polytime
  have hh : ComputableInPolyTime hFn encIn encUnary := by polytime
  have hM : ComputableInPolyTime MFn encIn encNat := by polytime
  have ht : ComputableInPolyTime tFn encIn encUnary := by polytime
  have hv0 : ComputableInPolyTime v0Fn encIn (encProd encNat encNat) := by polytime
  have hc0 : ComputableInPolyTime
      (fun x : α × List Bool => (V (x.1, vertexToCoins (mFn x) (hFn x) (v0Fn x))).toNat)
      encIn encUnary := by polytime
  have hpar : ComputableInPolyTime (fun x => ((x.1, mFn x), (hFn x, MFn x))) encIn encP := by
    polytime
  have hinit : ComputableInPolyTime
      (fun x => (v0Fn x, (V (x.1, vertexToCoins (mFn x) (hFn x) (v0Fn x))).toNat)) encIn encS := by
    polytime
  have hedges : ComputableInPolyTime edgesFn encIn (encList encBits) := by polytime
  have hB_poly : ComputableInPolyTime (fun x => 6 * hFn x + tFn x + 4) encIn encUnary := by
    polytime
  have hfold := ComputableInPolyTime.foldlWith (encA := encBits) (encL := encList encBits)
    (encB := encS) (encP := encP) hpar hedges hinit
    (computableInPolyTime_walkStep hV) hB_poly.polyBounded
    fun x i _ => walkStep_foldl_enc_length_le V x.1 (mFn x) (hFn x) (tFn x) i x.2
  exact hfold.snd'.of_enc_eq fun ⟨_, _⟩ => rfl

/-- Disjunction of a polynomial-time verifier along an expander walk is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_expanderWalkAny {α : Type} {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    (t p : Polynomial ℕ) :
    ComputableInPolyTime (expanderWalkAny enc t p V) (encProd enc encBits) encBool := by
  polytime [expanderWalkAny]

/-- Strict majority of a polynomial-time verifier along an expander walk is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_expanderWalkMajority {α : Type} {enc : α ↪ List Bool}
    {V : α × List Bool → Bool} (hV : ComputableInPolyTime V (encProd enc encBits) encBool)
    (t p : Polynomial ℕ) :
    ComputableInPolyTime (expanderWalkMajority enc t p V) (encProd enc encBits) encBool := by
  polytime [expanderWalkMajority]

/-! ### Exact equivalence between bit tapes and expander walks -/

private abbrev LazyShearEdge := (Fin 4 × Bool) ⊕ (Fin 4 × Bool)

private def zmodEquivFin (h : ℕ) : ZMod (2 ^ h) ≃ Fin (2 ^ h) where
  toFun a := ⟨a.val, a.val_lt⟩
  invFun k := (k.val : ZMod (2 ^ h))
  left_inv a := ZMod.natCast_zmod_val a
  right_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)

private def zmodEquivBitString (h : ℕ) : ZMod (2 ^ h) ≃ BitString h :=
  (zmodEquivFin h).trans (BitString.equivFin h).symm

private theorem ofFn_zmodEquivBitString (h : ℕ) (a : ZMod (2 ^ h)) :
    List.ofFn (zmodEquivBitString h a) = BitString.lowBits h a.val := by
  simpa only [zmodEquivBitString, zmodEquivFin, Equiv.trans_apply, Equiv.coe_fn_mk] using
    (BitString.lowBits_eq_ofFn_equivFin_symm h ⟨a.val, a.val_lt⟩).symm

private def vertexEquivBitString (h : ℕ) : (ZMod (2 ^ h) × ZMod (2 ^ h)) ≃ BitString (h + h) :=
  ((zmodEquivBitString h).prodCongr (zmodEquivBitString h)).trans (Fin.appendEquiv h h)

private theorem ofFn_vertexEquivBitString (h : ℕ) (v : ZMod (2 ^ h) × ZMod (2 ^ h)) :
    List.ofFn (vertexEquivBitString h v) =
      BitString.lowBits h v.1.val ++ BitString.lowBits h v.2.val := by
  rcases v with ⟨a, b⟩
  change List.ofFn (Fin.append (zmodEquivBitString h a) (zmodEquivBitString h b)) = _
  rw [List.ofFn_fin_append, ofFn_zmodEquivBitString, ofFn_zmodEquivBitString]

private def walkTapeEquiv (h t : ℕ) :
    BitString (2 * h + 4 * t) ≃ (ZMod (2 ^ h) × ZMod (2 ^ h)) × (Fin t → LazyShearEdge) :=
  (Equiv.arrowCongr (finCongr (by omega : 2 * h + 4 * t = (h + h) + t * 4))
      (Equiv.refl Bool)).trans
    ((Fin.appendEquiv (h + h) (t * 4)).symm.trans
      ((vertexEquivBitString h).symm.prodCongr
        (BitString.blocksEquiv.trans
          (Equiv.arrowCongr (Equiv.refl (Fin t)) lazyShearEdgeEquiv))))

private theorem ofFn_comp_finCongr {m n : ℕ} (h : m = n) (u : Fin n → Bool) :
    List.ofFn (fun i : Fin m => u (finCongr h i)) = List.ofFn u := by
  subst h
  rfl

private theorem ofFn_walkTapeEquiv_symm (h t : ℕ)
    (v : ZMod (2 ^ h) × ZMod (2 ^ h)) (edges : Fin t → LazyShearEdge) :
    List.ofFn ((walkTapeEquiv h t).symm (v, edges)) =
      (BitString.lowBits h v.1.val ++ BitString.lowBits h v.2.val) ++
        (List.ofFn fun i : Fin t => List.ofFn (lazyShearEdgeEquiv.symm (edges i))).flatten := by
  have hcast :
      List.ofFn ((walkTapeEquiv h t).symm (v, edges)) =
        List.ofFn (Fin.append (vertexEquivBitString h v)
          (BitString.blocksEquiv.symm fun i => lazyShearEdgeEquiv.symm (edges i))) := by
    have hfn :
        (walkTapeEquiv h t).symm (v, edges) =
          fun i : Fin (2 * h + 4 * t) =>
            (Fin.append (vertexEquivBitString h v)
              (BitString.blocksEquiv.symm fun i => lazyShearEdgeEquiv.symm (edges i)))
              (finCongr (by omega : 2 * h + 4 * t = (h + h) + t * 4) i) := by
      funext i
      rfl
    rw [hfn]
    exact ofFn_comp_finCongr (by omega : 2 * h + 4 * t = (h + h) + t * 4) _
  rw [hcast, List.ofFn_fin_append, ofFn_vertexEquivBitString, BitString.ofFn_blocksEquiv_symm]

private theorem foldl_walkStep_eq {α : Type} (V : α × List Bool → Bool) (a : α) (m h : ℕ) :
    ∀ (t : ℕ) (v₀ : ZMod (2 ^ h) × ZMod (2 ^ h)) (edges : Fin t → LazyShearEdge) (c₀ : ℕ),
      (List.ofFn fun i : Fin t => List.ofFn (lazyShearEdgeEquiv.symm (edges i))).foldl
          (walkStep V ((a, m), (h, 2 ^ h))) ((v₀.1.val, v₀.2.val), c₀) =
        ((((shearTranslation (2 ^ h)).lazy.walkAt (v₀, edges) t).1.val,
          ((shearTranslation (2 ^ h)).lazy.walkAt (v₀, edges) t).2.val),
         c₀ + ((Finset.range t).filter fun i =>
           V (a, vertexToCoins m h
             (((shearTranslation (2 ^ h)).lazy.walkAt (v₀, edges) (i + 1)).1.val,
              ((shearTranslation (2 ^ h)).lazy.walkAt (v₀, edges) (i + 1)).2.val)) = true).card)
  | 0, v₀, edges, c₀ => by
    simp only [List.ofFn_zero, List.foldl_nil, walkAt_zero, range_zero, filter_empty, card_empty,
      add_zero]
  | t + 1, v₀, edges, c₀ => by
    let G := (shearTranslation (2 ^ h)).lazy
    let v₁ := G.neighbor v₀ (edges 0)
    let c₁ := c₀ + (V (a, vertexToCoins m h (v₁.1.val, v₁.2.val))).toNat
    have hstep0 :
        shearStepNat (2 ^ h) (v₀.1.val, v₀.2.val)
            (List.ofFn (lazyShearEdgeEquiv.symm (edges 0))) =
          (v₁.1.val, v₁.2.val) := by
      simpa only [Equiv.apply_symm_apply] using
        shearStepNat_eq (2 ^ h) v₀ (lazyShearEdgeEquiv.symm (edges 0))
    have htail : ∀ k, G.walkAt (v₀, edges) (k + 1) = G.walkAt (v₁, Fin.tail edges) k := fun k => by
      have hc := G.walkAt_cons_succ v₀ (edges 0) (Fin.tail edges) k
      simpa only [Fin.cons_self_tail] using hc
    have hih := foldl_walkStep_eq V a m h t v₁ (Fin.tail edges) c₁
    rw [List.ofFn_succ, List.foldl_cons]
    have hws : walkStep V ((a, m), (h, 2 ^ h)) ((v₀.1.val, v₀.2.val), c₀)
        (List.ofFn (lazyShearEdgeEquiv.symm (edges 0))) = ((v₁.1.val, v₁.2.val), c₁) := by
      simp only [walkStep, hstep0, c₁]
    rw [hws]
    change (List.ofFn fun i : Fin t =>
        List.ofFn (lazyShearEdgeEquiv.symm (Fin.tail edges i))).foldl
      (walkStep V ((a, m), (h, 2 ^ h))) ((v₁.1.val, v₁.2.val), c₁) = _
    rw [hih]
    refine Prod.ext (by simp only [G, htail]) ?_
    have hcard :
        ((Finset.range (t + 1)).filter fun i =>
            V (a, vertexToCoins m h
              ((G.walkAt (v₀, edges) (i + 1)).1.val,
                (G.walkAt (v₀, edges) (i + 1)).2.val)) = true).card =
          (V (a, vertexToCoins m h (v₁.1.val, v₁.2.val))).toNat +
            ((Finset.range t).filter fun i =>
              V (a, vertexToCoins m h
                ((G.walkAt (v₁, Fin.tail edges) (i + 1)).1.val,
                  (G.walkAt (v₁, Fin.tail edges) (i + 1)).2.val)) = true).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
      simp only [htail, walkAt_zero]
      rw [Nat.add_comm]
      congr 1
      cases V (a, vertexToCoins m h (v₁.1.val, v₁.2.val)) <;> decide
    dsimp only [G] at hcard
    rw [hcard]
    dsimp only [c₁]
    omega

private theorem listRow_vertex_prefix (h : ℕ) (v₀ : ZMod (2 ^ h) × ZMod (2 ^ h))
    (rest : List Bool) :
    let w := BitString.lowBits h v₀.1.val ++ BitString.lowBits h v₀.2.val ++ rest
    BitString.binaryValue (BitString.listRow h 0 w).reverse = v₀.1.val ∧
      BitString.binaryValue (BitString.listRow h 1 w).reverse = v₀.2.val ∧
      w.drop (2 * h) = rest := by
  intro w
  have hw₀ : (BitString.lowBits h v₀.1.val).length = h := BitString.length_lowBits h v₀.1.val
  have hw₁ : (BitString.lowBits h v₀.2.val).length = h := BitString.length_lowBits h v₀.2.val
  have hrow0 : BitString.listRow h 0 w = BitString.lowBits h v₀.1.val := by
    simp only [w, BitString.listRow, Nat.zero_mul, List.drop_zero, List.append_assoc]
    exact List.take_left' hw₀
  have hrow1 : BitString.listRow h 1 w = BitString.lowBits h v₀.2.val := by
    simp only [w, BitString.listRow, Nat.one_mul, List.append_assoc]
    rw [List.drop_left' hw₀, List.append_assoc]
    exact List.take_left' hw₁
  refine ⟨?_, ?_, List.drop_left' (by rw [List.length_append, hw₀, hw₁]; omega)⟩
  · rw [hrow0, ← BitString.lsbValue_eq_binaryValue_reverse, BitString.lsbValue_lowBits v₀.1.val_lt]
  · rw [hrow1, ← BitString.lsbValue_eq_binaryValue_reverse, BitString.lsbValue_lowBits v₀.2.val_lt]

private theorem listRows_edgeLists_append {tVal : ℕ} (edges : Fin tVal → LazyShearEdge)
    (suffix : List Bool) :
    let edgeLists := List.ofFn fun i : Fin tVal => List.ofFn (lazyShearEdgeEquiv.symm (edges i))
    BitString.listRows tVal 4 (edgeLists.flatten ++ suffix) = edgeLists := by
  intro edgeLists
  apply List.ext_getElem (by simp [edgeLists])
  intro i _ hi₂
  simp only [BitString.listRows, List.getElem_map, List.getElem_range]
  have hflat := BitString.listRow_flatMap_append id edgeLists
    (fun l hl => by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.1 hl
      exact List.length_ofFn)
    suffix i (by simpa [edgeLists] using hi₂)
  simpa only [List.flatMap_id, id_eq] using hflat

private theorem expanderWalkAcceptCount_append {α : Type} {enc : α ↪ List Bool}
    (t p : Polynomial ℕ) (V : α × List Bool → Bool) (a : α)
    (pWalk : (ZMod (2 ^ ((p.eval (enc a).length + 1) / 2)) ×
        ZMod (2 ^ ((p.eval (enc a).length + 1) / 2))) ×
      (Fin (t.eval (enc a).length) → LazyShearEdge))
    (suffix : List Bool) :
    expanderWalkAcceptCount enc t p V
        (a, List.ofFn ((walkTapeEquiv ((p.eval (enc a).length + 1) / 2)
          (t.eval (enc a).length)).symm pWalk) ++ suffix) =
      (shearTranslation (2 ^ ((p.eval (enc a).length + 1) / 2))).lazy.visitCount
        (Finset.univ.filter fun v =>
          V (a, vertexToCoins (p.eval (enc a).length) ((p.eval (enc a).length + 1) / 2)
            (v.1.val, v.2.val)) = true) pWalk := by
  rcases pWalk with ⟨v₀, edges⟩
  let m := p.eval (enc a).length
  let h := (m + 1) / 2
  let tVal := t.eval (enc a).length
  let B : Finset (ZMod (2 ^ h) × ZMod (2 ^ h)) :=
    Finset.univ.filter fun v => V (a, vertexToCoins m h (v.1.val, v.2.val)) = true
  set edgeLists := List.ofFn fun i : Fin tVal => List.ofFn (lazyShearEdgeEquiv.symm (edges i))
  have hword :
      List.ofFn ((walkTapeEquiv h tVal).symm (v₀, edges)) ++ suffix =
        BitString.lowBits h v₀.1.val ++ BitString.lowBits h v₀.2.val ++
          (edgeLists.flatten ++ suffix) := by
    rw [ofFn_walkTapeEquiv_symm]
    simp only [edgeLists, List.append_assoc]
  obtain ⟨hval0, hval1, hdrop⟩ := listRow_vertex_prefix h v₀ (edgeLists.flatten ++ suffix)
  have hfold := foldl_walkStep_eq V a m h tVal v₀ edges
    (V (a, vertexToCoins m h (v₀.1.val, v₀.2.val))).toNat
  change expanderWalkAcceptCount enc t p V
      (a, List.ofFn ((walkTapeEquiv h tVal).symm (v₀, edges)) ++ suffix) =
    (shearTranslation (2 ^ h)).lazy.visitCount B (v₀, edges)
  rw [hword]
  dsimp only [expanderWalkAcceptCount]
  rw [hval0, hval1, hdrop, listRows_edgeLists_append edges suffix]
  change (edgeLists.foldl (walkStep V ((a, m), (h, 2 ^ h)))
      ((v₀.1.val, v₀.2.val), (V (a, vertexToCoins m h (v₀.1.val, v₀.2.val))).toNat)).2 = _
  rw [hfold]
  dsimp only [visitCount, B]
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ', walkAt_zero]
  simp only [mem_filter, mem_univ, true_and]
  rw [Nat.add_comm]
  congr 1
  cases V (a, vertexToCoins m h (v₀.1.val, v₀.2.val)) <;> decide

private theorem expanderWalkAcceptCount_ofFn {α : Type} {enc : α ↪ List Bool}
    (t p : Polynomial ℕ) (V : α × List Bool → Bool) (a : α)
    (r : BitString (2 * ((p.eval (enc a).length + 1) / 2) + 4 * t.eval (enc a).length)) :
    expanderWalkAcceptCount enc t p V (a, List.ofFn r) =
      (shearTranslation (2 ^ ((p.eval (enc a).length + 1) / 2))).lazy.visitCount
        (Finset.univ.filter fun v =>
          V (a, vertexToCoins (p.eval (enc a).length) ((p.eval (enc a).length + 1) / 2)
            (v.1.val, v.2.val)) = true)
        (walkTapeEquiv ((p.eval (enc a).length + 1) / 2) (t.eval (enc a).length) r) := by
  have h := expanderWalkAcceptCount_append t p V a
    (walkTapeEquiv ((p.eval (enc a).length + 1) / 2) (t.eval (enc a).length) r) []
  simpa only [Equiv.symm_apply_apply, List.append_nil] using h

private theorem expanderWalkAcceptCount_ofFn_ge {α : Type} {enc : α ↪ List Bool}
    (t p : Polynomial ℕ) (V : α × List Bool → Bool) (a : α) {K : ℕ}
    (hK : 2 * ((p.eval (enc a).length + 1) / 2) + 4 * t.eval (enc a).length ≤ K)
    (r : BitString K) :
    let h := (p.eval (enc a).length + 1) / 2
    let tVal := t.eval (enc a).length
    let L := 2 * h + 4 * tVal
    expanderWalkAcceptCount enc t p V (a, List.ofFn r) =
      (shearTranslation (2 ^ h)).lazy.visitCount
        (Finset.univ.filter fun v =>
          V (a, vertexToCoins (p.eval (enc a).length) h (v.1.val, v.2.val)) = true)
        (walkTapeEquiv h tVal (BitString.ofList L ((List.ofFn r).take L))) := by
  intro h tVal L
  let r₀ : BitString L := BitString.ofList L ((List.ofFn r).take L)
  have hr₀ : List.ofFn r₀ = (List.ofFn r).take L :=
    BitString.ofFn_ofList (by rw [List.length_take, List.length_ofFn]; exact Nat.min_eq_left hK)
  have h1 := expanderWalkAcceptCount_append t p V a (walkTapeEquiv h tVal r₀) ((List.ofFn r).drop L)
  rwa [Equiv.symm_apply_apply, hr₀, List.take_append_drop] at h1

private theorem expanderWalkAcceptCount_eq_take {α : Type} {enc : α ↪ List Bool}
    (t p : Polynomial ℕ) (V : α × List Bool → Bool) (a : α) {K : ℕ}
    (hK : 2 * ((p.eval (enc a).length + 1) / 2) + 4 * t.eval (enc a).length ≤ K)
    (r : BitString K) :
    expanderWalkAcceptCount enc t p V (a, List.ofFn r) =
      expanderWalkAcceptCount enc t p V
        (a, (List.ofFn r).take
          (2 * ((p.eval (enc a).length + 1) / 2) + 4 * t.eval (enc a).length)) := by
  let L := 2 * ((p.eval (enc a).length + 1) / 2) + 4 * t.eval (enc a).length
  have hr₀ : List.ofFn (BitString.ofList L ((List.ofFn r).take L)) = (List.ofFn r).take L :=
    BitString.ofFn_ofList (by rw [List.length_take, List.length_ofFn]; exact Nat.min_eq_left hK)
  rw [expanderWalkAcceptCount_ofFn_ge t p V a hK r, ← hr₀, expanderWalkAcceptCount_ofFn,
    BitString.ofList_ofFn]

private theorem dens_vertex_good {α : Type} (V : α × List Bool → Bool) (a : α) (m h : ℕ)
    (hm : m ≤ h + h) (b : Bool) :
    let B : Finset (ZMod (2 ^ h) × ZMod (2 ^ h)) :=
      Finset.univ.filter fun v => V (a, vertexToCoins m h (v.1.val, v.2.val)) = b
    (dens B : ℝ) =
      ((Finset.univ.filter fun r : BitString m => V (a, List.ofFn r) = b).card : ℝ) /
        (2 ^ m : ℝ) := by
  intro B
  have hcardB : B.card =
      (Finset.univ.filter fun u : BitString (h + h) =>
        V (a, (List.ofFn u).take m) = b).card := by
    refine Finset.card_equiv (vertexEquivBitString h) fun v => ?_
    dsimp only [B]
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ofFn_vertexEquivBitString, vertexToCoins]
  have hcardV : Fintype.card (ZMod (2 ^ h) × ZMod (2 ^ h)) = 2 ^ (h + h - m) * 2 ^ m := by
    rw [Fintype.card_prod, ZMod.card, ← pow_add, ← pow_add, Nat.sub_add_cancel hm]
  rw [dens_eq_card_div_card, hcardB, BitString.card_filter_take hm (fun w => V (a, w) = b), hcardV]
  push_cast
  have hpos : (2 : ℝ) ^ (h + h - m) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hpos]

private theorem card_walk_domain_eq_two_pow (h tVal : ℕ) :
    Fintype.card ((ZMod (2 ^ h) × ZMod (2 ^ h)) × (Fin tVal → LazyShearEdge)) =
      2 ^ (2 * h + 4 * tVal) := by
  have hcardE : Fintype.card LazyShearEdge = 2 ^ 4 := by decide
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_fun, hcardE,
    Fintype.card_fin, ← pow_add, ← pow_mul, ← pow_add]
  congr 1
  omega

/-- Shared lazy shear-translation walk tail wrapper for `PromiseRP` (`d = 0`) and `PromiseBPP`
(`d = 1`) amplification: lifts a walk-space bad event `S` with exponential tail
`dens S ≤ 2 ^ d * exp (-(q(|enc a|) + d))` directly to `ErrorExponentAt enc q P W a b`. -/
private theorem expanderWalk_errorExponentAt_of_tail {α : Type} {enc : α ↪ List Bool}
    {q t p P : Polynomial ℕ} {V W : α × List Bool → Bool} {a : α} {b : Bool}
    (d : ℕ) (pred : ℕ → Bool)
    (hW : ∀ r, W (a, r) = pred (expanderWalkAcceptCount enc t p V (a, r)))
    (hP : 2 * ((p.eval (enc a).length + 1) / 2) + 4 * t.eval (enc a).length ≤
      P.eval (enc a).length)
    (S : Finset ((ZMod (2 ^ ((p.eval (enc a).length + 1) / 2)) ×
        ZMod (2 ^ ((p.eval (enc a).length + 1) / 2))) ×
      (Fin (t.eval (enc a).length) → LazyShearEdge)))
    (hsub :
      let m := p.eval (enc a).length
      let hBit := (m + 1) / 2
      let G := (shearTranslation (2 ^ hBit)).lazy
      let A := Finset.univ.filter fun v : ZMod (2 ^ hBit) × ZMod (2 ^ hBit) =>
        V (a, vertexToCoins m hBit (v.1.val, v.2.val)) = true
      (dens A : ℝ) =
        ((Finset.univ.filter fun r : BitString m => V (a, List.ofFn r) = true).card : ℝ) /
          (2 ^ m : ℝ) →
      ∀ pWalk, pred (G.visitCount A pWalk) = !b → pWalk ∈ S)
    (htail :
      let m := p.eval (enc a).length
      let hBit := (m + 1) / 2
      let G := (shearTranslation (2 ^ hBit)).lazy
      let A := Finset.univ.filter fun v : ZMod (2 ^ hBit) × ZMod (2 ^ hBit) =>
        V (a, vertexToCoins m hBit (v.1.val, v.2.val)) = true
      (dens A : ℝ) =
        ((Finset.univ.filter fun r : BitString m => V (a, List.ofFn r) = true).card : ℝ) /
          (2 ^ m : ℝ) →
      (1 / 8192 : ℝ) ≤ 1 - G.spectralExpansion →
      (dens S : ℝ) ≤ (2 : ℝ) ^ d * Real.exp (-((q.eval (enc a).length + d : ℕ) : ℝ))) :
    ErrorExponentAt enc q P W a b := by
  let m := p.eval (enc a).length
  let h := (m + 1) / 2
  let tVal := t.eval (enc a).length
  let L := 2 * h + 4 * tVal
  let K := P.eval (enc a).length
  have hdensA := dens_vertex_good V a m h (by omega) true
  have hlam := spectralExpansion_lazy_shearTranslation_le (2 ^ h)
  have hS_le := htail hdensA (by linarith)
  have hdens : (2 : ℝ) ^ q.eval (enc a).length * (dens S : ℝ) ≤ 1 :=
    calc (2 : ℝ) ^ q.eval (enc a).length * (dens S : ℝ)
        ≤ (2 : ℝ) ^ q.eval (enc a).length *
            ((2 : ℝ) ^ d * Real.exp (-((q.eval (enc a).length + d : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hS_le (by positivity)
      _ = (2 : ℝ) ^ (q.eval (enc a).length + d) *
            Real.exp (-((q.eval (enc a).length + d : ℕ) : ℝ)) := by
          rw [pow_add, mul_assoc]
      _ ≤ 1 := (mul_le_mul_of_nonneg_right (Real.two_pow_le_exp _) (Real.exp_pos _).le).trans_eq
            (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  unfold ErrorExponentAt
  have htake :
      (Finset.univ.filter fun r : BitString K => W (a, List.ofFn r) = !b).card =
        2 ^ (K - L) *
          (Finset.univ.filter fun r : BitString L => W (a, List.ofFn r) = !b).card := by
    rw [← BitString.card_filter_take hP (fun w => W (a, w) = !b)]
    refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
    rw [hW, hW, expanderWalkAcceptCount_eq_take t p V a hP r]
  have hleS :
      (Finset.univ.filter fun r : BitString L => W (a, List.ofFn r) = !b).card ≤ S.card := by
    let e := walkTapeEquiv h tVal
    have hcard :
        (Finset.univ.filter fun r : BitString L => W (a, List.ofFn r) = !b).card =
          (Finset.univ.filter fun pWalk => W (a, List.ofFn (e.symm pWalk)) = !b).card :=
      Finset.card_equiv e fun r => by
        simp only [mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
    rw [hcard]
    refine Finset.card_le_card fun pWalk hp => ?_
    simp only [mem_filter, mem_univ, true_and] at hp
    rw [hW, expanderWalkAcceptCount_ofFn, Equiv.apply_symm_apply] at hp
    exact hsub hdensA pWalk hp
  have hnatS : 2 ^ q.eval (enc a).length * S.card ≤ 2 ^ L := by
    rw [dens_eq_card_div_card, card_walk_domain_eq_two_pow] at hdens
    push_cast at hdens
    have hreal : (2 : ℝ) ^ q.eval (enc a).length * (S.card : ℝ) ≤ (2 : ℝ) ^ L := by
      rwa [← mul_div_assoc, div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ L)] at hdens
    exact_mod_cast hreal
  rw [htake]
  calc 2 ^ q.eval (enc a).length *
        (2 ^ (K - L) * (Finset.univ.filter fun r : BitString L => W (a, List.ofFn r) = !b).card)
      = 2 ^ (K - L) * (2 ^ q.eval (enc a).length *
          (Finset.univ.filter fun r : BitString L => W (a, List.ofFn r) = !b).card) := by ring
    _ ≤ 2 ^ (K - L) * (2 ^ q.eval (enc a).length * S.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hleS)
    _ ≤ 2 ^ (K - L) * 2 ^ L := Nat.mul_le_mul_left _ hnatS
    _ = 2 ^ K := by rw [← pow_add, Nat.sub_add_cancel hP]

private abbrev goodVertexSet {α : Type} (V : α × List Bool → Bool) (a : α) (m hBit : ℕ) :
    Finset (ZMod (2 ^ hBit) × ZMod (2 ^ hBit)) :=
  Finset.univ.filter fun v => V (a, vertexToCoins m hBit (v.1.val, v.2.val)) = true

private theorem expanderWalk_tapeLen_le (p q : Polynomial ℕ) (k n : ℕ) :
    2 * ((p.eval n + 1) / 2) + 4 * (Polynomial.C k * q).eval n ≤
      (p + 1 + Polynomial.C (4 * k) * q).eval n := by
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C]
  have : 4 * (k * q.eval n) = 4 * k * q.eval n := by ring
  omega

/-! ### Additive-randomness expander-walk amplification for `PromiseRP` and `RP` -/

private theorem expanderWalk_rp_yes_tail {hBit qVal tVal : ℕ}
    {A : Finset (ZMod (2 ^ hBit) × ZMod (2 ^ hBit))}
    (htVal : tVal = expanderRpStepFactor * qVal)
    (hdens_half : (1 / 2 : ℝ) ≤ (dens A : ℝ))
    (hgap : (1 / 8192 : ℝ) ≤ 1 - (shearTranslation (2 ^ hBit)).lazy.spectralExpansion) :
    let G := (shearTranslation (2 ^ hBit)).lazy
    let S := Finset.univ.filter fun pWalk :
        (ZMod (2 ^ hBit) × ZMod (2 ^ hBit)) × (Fin tVal → LazyShearEdge) =>
      ∀ i ≤ tVal, G.walkAt pWalk i ∉ A
    (dens S : ℝ) ≤ (2 : ℝ) ^ 0 * Real.exp (-((qVal + 0 : ℕ) : ℝ)) := by
  intro G S
  have hhit := G.dens_filter_forall_walkAt_notMem_le A tVal
  have h1sub : (1 : ℝ) - (dens A : ℝ) ≤ 1 := by
    have : (0 : ℝ) ≤ (dens A : ℝ) := by positivity
    linarith
  have hbase_nonneg : 0 ≤ 1 - (1 - G.spectralExpansion) * (dens A : ℝ) := by
    have h1 : 0 ≤ G.spectralExpansion := G.spectralExpansion_nonneg
    have h2 : (dens A : ℝ) ≤ 1 := by
      simpa only [NNRat.cast_one] using (NNRat.cast_le (K := ℝ)).2 (dens_le_one (s := A))
    nlinarith
  have hpow_le : (1 - (1 - G.spectralExpansion) * (dens A : ℝ)) ^ tVal ≤
      Real.exp (-((qVal : ℕ) : ℝ)) :=
    Real.one_sub_pow_le_exp (by linarith) <| by
      have hqt : (qVal : ℝ) = (tVal : ℝ) * (1 / 16384 : ℝ) := by
        rw [htVal, expanderRpStepFactor]; push_cast; ring
      have hstep : (1 / 16384 : ℝ) ≤ (1 - G.spectralExpansion) * (dens A : ℝ) := by nlinarith
      nlinarith [Nat.cast_nonneg (α := ℝ) tVal]
  simpa only [pow_zero, one_mul, add_zero] using hhit.trans
    ((mul_le_mul h1sub hpow_le (pow_nonneg hbase_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- **Randomness-efficient one-sided error amplification** ([AjtaiKomlosSzemeredi1987],
[ImpagliazzoZuckerman1989], [HooryLinialWigderson2006]): walking for
`expanderRpStepFactor * q(n)` steps on `(shearTranslation (2 ^ ((p(n) + 1) / 2))).lazy` reduces
the one-sided error of `V` to at most `2 ^ (-q(n))` using only `p(n) + 1 + 65536 * q(n)` random
bits (additive in `q(n)` rather than multiplicative `q(n) * p(n)`). -/
theorem PromiseProblem.SolvesWithOneSidedError.expanderWalk {α : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool} {Q : PromiseProblem α}
    (h : Q.SolvesWithOneSidedError enc p V) (q : Polynomial ℕ) :
    Q.SolvesWithOneSidedErrorExponent enc q
      (p + 1 + Polynomial.C (4 * expanderRpStepFactor) * q)
      (expanderWalkAny enc (Polynomial.C expanderRpStepFactor * q) p V) := by
  let tPoly := Polynomial.C expanderRpStepFactor * q
  let P := p + 1 + Polynomial.C (4 * expanderRpStepFactor) * q
  intro a
  let n := (enc a).length
  let m := p.eval n
  let hBit := (m + 1) / 2
  let tVal := tPoly.eval n
  have hP : 2 * hBit + 4 * tVal ≤ P.eval n :=
    expanderWalk_tapeLen_le p q expanderRpStepFactor n
  let A := goodVertexSet V a m hBit
  constructor
  · intro ha
    let G := (shearTranslation (2 ^ hBit)).lazy
    refine expanderWalk_errorExponentAt_of_tail 0 (fun c => decide (0 < c)) (fun _ => rfl) hP
      (Finset.univ.filter fun pWalk => ∀ i ≤ tVal, G.walkAt pWalk i ∉ A)
      (fun _ pWalk hp => ?_) (fun hdensA hgap => ?_)
    · rw [Bool.not_true, decide_eq_false_iff_not, not_lt, Nat.le_zero, visitCount,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hp
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        fun i hi => hp (Finset.mem_range.2 (Nat.lt_succ_of_le hi))⟩
    · have hdens_half : (1 / 2 : ℝ) ≤ (dens A : ℝ) := by
        rw [hdensA, div_le_div_iff₀ (by norm_num) (by positivity)]
        have hhalf := (h a).1 ha
        dsimp only [acceptCount] at hhalf
        cast_linarith
      have htVal : tVal = expanderRpStepFactor * q.eval n := by
        simp only [tVal, tPoly, Polynomial.eval_mul, Polynomial.eval_C]
      exact expanderWalk_rp_yes_tail htVal hdens_half hgap
  · intro ha r
    have hAempty : A = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro v _
      have hlen : (vertexToCoins m hBit (v.1.val, v.2.val)).length = m := by
        simp only [vertexToCoins, List.length_take, List.length_append, BitString.length_lowBits]
        omega
      have hfalse := (h a).2 ha (BitString.ofList m (vertexToCoins m hBit (v.1.val, v.2.val)))
      rw [BitString.ofFn_ofList hlen] at hfalse
      simp [hfalse]
    have hzero : expanderWalkAcceptCount enc tPoly p V (a, List.ofFn r) = 0 := by
      rw [expanderWalkAcceptCount_ofFn_ge tPoly p V a hP r]
      change (shearTranslation (2 ^ hBit)).lazy.visitCount A _ = 0
      rw [hAempty, visitCount_empty]
    change decide (0 < expanderWalkAcceptCount enc tPoly p V (a, List.ofFn r)) = false
    rw [hzero]
    rfl

/-- **Additive-randomness characterization of `PromiseRP`** ([AjtaiKomlosSzemeredi1987],
[ImpagliazzoZuckerman1989]): a promise problem lies in `PromiseRP` if and only if there exist a
base randomness polynomial `p` and a constant `C` (independent of `q`) such that for every
error-exponent polynomial `q`, `Q` is solved in polynomial time with one-sided error at most
`2 ^ (-q(n))` using only `p(n) + C * q(n)` random bits. -/
theorem mem_PromiseRP_iff_exists_additiveRandomness {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} :
    Q ∈ PromiseRP enc ↔
      ∃ (p : Polynomial ℕ) (C : ℕ), ∀ q : Polynomial ℕ, ∃ V : α × List Bool → Bool,
        ComputableInPolyTime V (encProd enc encBits) encBool ∧
          Q.SolvesWithOneSidedErrorExponent enc q (p + Polynomial.C C * q) V := by
  constructor
  · rintro ⟨p, V, hV, h⟩
    refine ⟨p + 1, 4 * expanderRpStepFactor, fun q =>
      ⟨expanderWalkAny enc (Polynomial.C expanderRpStepFactor * q) p V,
        computableInPolyTime_expanderWalkAny hV _ _, h.expanderWalk q⟩⟩
  · rintro ⟨p, C, h⟩
    obtain ⟨V, hV, h1⟩ := h 1
    exact ⟨p + Polynomial.C C * 1, V, hV, h1.solvesWithOneSidedError fun _ => by simp⟩

/-- **Additive-randomness characterization of `RP`** ([AjtaiKomlosSzemeredi1987],
[ImpagliazzoZuckerman1989]): a decision problem lies in `RP` if and only if there exist a base
randomness polynomial `p` and a constant `C` (independent of `q`) such that for every
error-exponent polynomial `q`, `A` is decided in polynomial time with one-sided error at most
`2 ^ (-q(n))` using only `p(n) + C * q(n)` random bits. -/
theorem mem_RP_iff_exists_additiveRandomness {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ RP enc ↔
      ∃ (p : Polynomial ℕ) (C : ℕ), ∀ q : Polynomial ℕ, ∃ V : α × List Bool → Bool,
        ComputableInPolyTime V (encProd enc encBits) encBool ∧
          DecidesWithOneSidedErrorExponent enc q (p + Polynomial.C C * q) V A :=
  mem_PromiseRP_iff_exists_additiveRandomness (Q := PromiseProblem.ofSet A)

/-! ### Additive-randomness expander-walk amplification for `PromiseBPP` and `BPP` -/

private theorem expanderWalk_bpp_deviation_of_wrong {α : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool} {a : α} {b : Bool}
    (h : BoundedErrorAt enc p V a b) {tVal c : ℕ} {d : ℝ}
    (hd : d = ((Finset.univ.filter fun r : BitString (p.eval (enc a).length) =>
        V (a, List.ofFn r) = true).card : ℝ) / (2 ^ p.eval (enc a).length : ℝ))
    (hp : decide (tVal + 1 < 2 * c) = !b) :
    (1 / 8 : ℝ) < |(c : ℝ) / ((tVal : ℝ) + 1) - d| := by
  have htPos : (0 : ℝ) < (tVal : ℝ) + 1 := by positivity
  have hmPos : (0 : ℝ) < (2 : ℝ) ^ p.eval (enc a).length := by positivity
  cases b
  · rw [Bool.not_false, decide_eq_true_iff] at hp
    have havg : (1 / 2 : ℝ) < (c : ℝ) / ((tVal : ℝ) + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) htPos]
      cast_linarith
    have hd_le : d ≤ 1 / 3 := by
      rw [hd, div_le_div_iff₀ hmPos (by norm_num)]
      have hle := boundedErrorAt_false_iff.1 h
      dsimp only [acceptCount] at hle
      cast_linarith
    exact (by linarith : (1 / 8 : ℝ) < (c : ℝ) / ((tVal : ℝ) + 1) - d).trans_le (le_abs_self _)
  · rw [Bool.not_true, decide_eq_false_iff_not, not_lt] at hp
    have havg : (c : ℝ) / ((tVal : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ htPos (by norm_num)]
      cast_linarith
    have hd_ge : (2 / 3 : ℝ) ≤ d := by
      rw [hd, div_le_div_iff₀ (by norm_num) hmPos]
      have hge := boundedErrorAt_true_iff.1 h
      dsimp only [acceptCount] at hge
      cast_linarith
    exact (by linarith : (1 / 8 : ℝ) < d - (c : ℝ) / ((tVal : ℝ) + 1)).trans_le
      (by rw [abs_sub_comm]; exact le_abs_self _)

/-- **Per-instance randomness-efficient bounded-error amplification** ([CohenWigderson1989],
[ImpagliazzoZuckerman1989], [Gillman1998], [HooryLinialWigderson2006]): taking the strict majority
over `expanderBppStepFactor * (q(n) + 1) + 1` vertices of a lazy shear-translation walk reduces
error from `1 / 3` to at most `2 ^ (-q(n))` using only
`p(n) + 1 + 4 * expanderBppStepFactor * (q(n) + 1)` random bits. -/
theorem BoundedErrorAt.expanderWalk {α : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool} {a : α} {b : Bool}
    (h : BoundedErrorAt enc p V a b) (q : Polynomial ℕ) :
    ErrorExponentAt enc q
      (p + 1 + Polynomial.C (4 * expanderBppStepFactor) * (q + 1))
      (expanderWalkMajority enc (Polynomial.C expanderBppStepFactor * (q + 1)) p V) a b := by
  let tPoly := Polynomial.C expanderBppStepFactor * (q + 1)
  let n := (enc a).length
  let hBit := (p.eval n + 1) / 2
  let tVal := tPoly.eval n
  let G := (shearTranslation (2 ^ hBit)).lazy
  let B := goodVertexSet V a (p.eval n) hBit
  refine expanderWalk_errorExponentAt_of_tail 1 (fun c => decide (tVal + 1 < 2 * c))
    (fun _ => rfl) (expanderWalk_tapeLen_le p (q + 1) expanderBppStepFactor n)
    (Finset.univ.filter fun pWalk =>
      (1 / 8 : ℝ) < |(G.visitCount B pWalk : ℝ) / ((tVal : ℝ) + 1) - (dens B : ℝ)|)
    (fun hdensB _ hp => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      expanderWalk_bpp_deviation_of_wrong h hdensB hp⟩)
    (fun _ hgap => ?_)
  have hchern := G.dens_filter_abs_visitCount_div_sub_dens_gt_le B (δ := (1 / 8 : ℝ))
    (by norm_num) tVal
  have htNat : tVal = 18874368 * (q.eval n + 1) := by
    simp only [tVal, tPoly, expanderBppStepFactor, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_one]
  have hexp_arg :
      -(1 - G.spectralExpansion) * (1 / 8 : ℝ) ^ 2 * ((tVal : ℝ) + 1) / 36 ≤
        -((q.eval n + 1 : ℕ) : ℝ) := by
    have htReal : (18874368 : ℝ) * ((q.eval n + 1 : ℕ) : ℝ) ≤ (tVal : ℝ) + 1 := by
      rw [htNat]
      cast_linarith
    nlinarith
  simpa only [pow_one] using
    hchern.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by norm_num))

/-- **Randomness-efficient bounded-error amplification for promise problems**
([CohenWigderson1989], [ImpagliazzoZuckerman1989], [Gillman1998]): strict majority over
`expanderBppStepFactor * (q(n) + 1) + 1` vertices of a lazy shear-translation walk achieves
`2 ^ (-q(n))` error using only `p(n) + 1 + 4 * expanderBppStepFactor * (q(n) + 1)` random bits. -/
theorem PromiseProblem.SolvesWithBoundedError.expanderWalk {α : Type} {enc : α ↪ List Bool}
    {p : Polynomial ℕ} {V : α × List Bool → Bool} {Q : PromiseProblem α}
    (h : Q.SolvesWithBoundedError enc p V) (q : Polynomial ℕ) :
    Q.SolvesWithErrorExponent enc q
      (p + 1 + Polynomial.C (4 * expanderBppStepFactor) * (q + 1))
      (expanderWalkMajority enc (Polynomial.C expanderBppStepFactor * (q + 1)) p V) :=
  fun a => ⟨fun ha => ((h a).1 ha).expanderWalk q, fun ha => ((h a).2 ha).expanderWalk q⟩

/-- **Additive-randomness characterization of `PromiseBPP`** ([CohenWigderson1989],
[ImpagliazzoZuckerman1989], [Gillman1998]): a promise problem lies in `PromiseBPP` if and only if
there exist a base randomness polynomial `p` and a constant `C` (independent of `q`) such that for
every error-exponent polynomial `q`, `Q` is solved in polynomial time with error at most
`2 ^ (-q(n))` using only `p(n) + C * q(n)` random bits. -/
theorem mem_PromiseBPP_iff_exists_additiveRandomness {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} :
    Q ∈ PromiseBPP enc ↔
      ∃ (p : Polynomial ℕ) (C : ℕ), ∀ q : Polynomial ℕ, ∃ V : α × List Bool → Bool,
        ComputableInPolyTime V (encProd enc encBits) encBool ∧
          Q.SolvesWithErrorExponent enc q (p + Polynomial.C C * q) V := by
  constructor
  · rintro ⟨p, V, hV, h⟩
    refine ⟨p + 1 + Polynomial.C (4 * expanderBppStepFactor), 4 * expanderBppStepFactor, fun q =>
      ⟨expanderWalkMajority enc (Polynomial.C expanderBppStepFactor * (q + 1)) p V,
        computableInPolyTime_expanderWalkMajority hV _ _, ?_⟩⟩
    have hpoly :
        p + 1 + Polynomial.C (4 * expanderBppStepFactor) +
            Polynomial.C (4 * expanderBppStepFactor) * q =
          p + 1 + Polynomial.C (4 * expanderBppStepFactor) * (q + 1) := by
      ring
    rw [hpoly]
    exact h.expanderWalk q
  · rintro ⟨p, C, h⟩
    obtain ⟨V, hV, h2⟩ := h 2
    exact ⟨p + Polynomial.C C * 2, V, hV, h2.solvesWithBoundedError fun _ => by simp⟩

/-- **Additive-randomness characterization of `BPP`** ([CohenWigderson1989],
[ImpagliazzoZuckerman1989], [Gillman1998]): a decision problem lies in `BPP` if and only if there
exist a base randomness polynomial `p` and a constant `C` (independent of `q`) such that for every
error-exponent polynomial `q`, `A` is decided in polynomial time with error at most `2 ^ (-q(n))`
using only `p(n) + C * q(n)` random bits. -/
theorem mem_BPP_iff_exists_additiveRandomness {α : Type} {enc : α ↪ List Bool} {A : Set α} :
    A ∈ BPP enc ↔
      ∃ (p : Polynomial ℕ) (C : ℕ), ∀ q : Polynomial ℕ, ∃ V : α × List Bool → Bool,
        ComputableInPolyTime V (encProd enc encBits) encBool ∧
          DecidesWithErrorExponent enc q (p + Polynomial.C C * q) V A :=
  mem_PromiseBPP_iff_exists_additiveRandomness (Q := PromiseProblem.ofSet A)

end Cslib.Complexity
