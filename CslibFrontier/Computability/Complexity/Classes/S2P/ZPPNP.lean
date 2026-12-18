/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.Oracle.ZPPNP
public import CslibFrontier.Computability.Complexity.Classes.S2P

import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone
import CslibFrontier.Computability.Complexity.Classes.Oracle.Substitution
import CslibFrontier.Computability.Complexity.Classes.PH.Oracle
import CslibFrontier.Computability.Complexity.Classes.S2P.Cai
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.AffineHash
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cai's theorem: `S₂P ⊆ ZPP^NP`, `MA ⊆ ZPP^NP`, and fixed-polynomial circuit lower bounds

Jin-Yi Cai ([Cai][Cai2007]) proved that every problem in symmetric alternation
`S₂P` (`Cslib.Complexity.S2P`) is decidable in zero-error probabilistic polynomial time with an `NP`
oracle (`S₂P ⊆ ZPP^NP`), building on `Cslib.Complexity.ZPPWithOracle` from
`CslibFrontier/Computability/Complexity/Classes/Oracle/ZPPNP.lean`. Combined with
Russell–Sundaram `MA ⊆ S₂P` (`Cslib.Complexity.MA_subset_S2P`) and the Cai–Sengupta
fixed-polynomial circuit lower bound in `S₂P` (`Cslib.Complexity.exists_mem_S2P_notMem_SIZE`), this
yields unconditional `ZPP^NP` circuit lower bounds (`∀ k, ZPP^NP ⊄ SIZE(O(n ^ k))`).

## Algorithm and proof overview

Let `(p, q, V)` be an `S₂^O` verifier for `A` on encoding `enc`, with witness lengths
`m = p(|enc a|)` (`y`) and `mZ = q(|enc a|)` (`z`). After extending `V` to a polynomial-time
`O`-oracle verifier `V_raw` on raw bitstring pairs via
`ComputableInPolyTimeWithOracle.exists_bool_extension`, all existential checks reduce cleanly to a
single `NP^O` language `caiOracle V_raw` (and, at `O = ∅`, to `encCNF '' SAT` via Cook–Levin).

Cai's adaptive zero-error `WordQueryComp` algorithm runs `m + 1` rounds (`t = 0, …, m`) on a
single fixed-width block of `k = 16 * (m + mZ + 4)` independent pairwise-independent `𝔽₂`-affine
hashes `h_{t,i} : {0, 1}^m → {0, 1}^{m - t + 1}` per round, maintaining a list `S_t` of
counterexamples `z` (`|S_t| ≤ t`, starting from `S_0 = []`):

1. **YES survivability check `Q_Y(S_t)`**: query `∃ y ∈ {0, 1}^m, ∀ z ∈ S_t, V_raw(enc a, yz) = 1`.
   If false, halt and output `some false` (sound: any `a ∈ A` has an irrefutable `y*`).
2. **Hashed sample list `T_t`**: for each `i < k`, query `∃ y ∈ Y_t, h_{t,i}(y) = 0`; when true,
   extract one such `y` via bit-by-bit prefix self-reduction and append it to `T_t`.
3. **NO killer search `Q_Z(T_t)`**: query `∃ z ∈ {0, 1}^{mZ}, ∀ y ∈ T_t, V_raw(enc a, yz) = 0`.
   If false, halt and output `some true` (sound: any `a ∉ A` has an irrefutable `z*`). Otherwise
   extract such a `z_t` via prefix self-reduction and set `S_{t+1} = S_t ++ [z_t]`.
4. **Final emptiness check `Q_Y(S_{m+1})`**: after all `m + 1` rounds complete without halting,
   query `Q_Y(S_{m+1})` once more; if false, output `some false`, else output `none`. Including
   Step 4 ensures `m = 0` and final-round halving (`#Y_{m+1} = 0`) output `some false` cleanly.

By inclusion–exclusion for pairwise-independent hashing, whenever `#Y_t ≤ 2 ^ (m - t)` and some
`z` retains more than `2 ^ (m - t - 1)` surviving strings of `Y_t`, a single hash trial isolates a
unique surviving `y₀ ∈ G_z` with probability strictly greater than `1 / 16` (at least `1 / 2` when
`t = m`, and strictly greater than `1 / 8` when `t < m`). Thus `k = 16 * (m + mZ + 4)` trials
miss every bad `z` across all `m + 1` rounds with total probability at most
`(m + 1) * 2 ^ mZ * (15 / 16) ^ k ≤ 1 / 16 < 1 / 2`.

## Main definitions

* `Cslib.Complexity.ZPPNP`: `⋃ O ∈ NP encBits, ZPPWithOracle O enc`.

## Main results

* `Cslib.Complexity.compl_mem_ZPPNP_iff`: complement closure of `ZPP^NP`.
* `Cslib.Complexity.ZPPNP_subset_SigmaP_two_inter_PiP_two`: `ZPP^NP ⊆ Σ₂P ∩ Π₂P`.
* `Cslib.Complexity.PolyTimeReducible.ZPPWithOracle_subset`,
  `Cslib.Complexity.PolyTimeReducible.mem_ZPPWithOracle`,
  `Cslib.Complexity.PolyTimeReducible.mem_ZPPNP`,
  `Cslib.Complexity.ZPPNP_eq_ZPPWithOracle_image_SAT`: oracle monotonicity, many-one reduction
  closure, and `SAT` collapse `ZPP^NP = ZPP^(encCNF '' SAT)`.
* `Cslib.Complexity.exists_mem_NPWithOracle_and_mem_ZPPWithOracle_of_isS2PVerifier`:
  relativized **Cai's theorem** (`S₂^O ⊆ ⋃ O' ∈ NP^O, ZPP^{O'}`) in verifier form [Cai2007].
* `Cslib.Complexity.S2P_subset_ZPPWithOracle_image_SAT`,
  `Cslib.Complexity.S2P_subset_ZPPNP`: **Cai's theorem** `S₂P ⊆ ZPP^SAT = ZPP^NP` [Cai2007].
* `Cslib.Complexity.MA_subset_ZPPNP`, `Cslib.Complexity.BPP_subset_ZPPNP`:
  `BPP ⊆ MA ⊆ ZPP^NP`.
* `Cslib.Complexity.exists_mem_ZPPNP_notMem_SIZE`:
  unconditional fixed-polynomial Boolean circuit lower bounds in `ZPP^NP`.

## References

* [J.-Y. Cai, *S₂^p ⊆ ZPP^{NP}*][Cai2007]
-/

public section

namespace Cslib.Complexity

open Finset Probability Turing.MultiTapeTM BitString LinearHash


variable {α β : Type} {enc : α ↪ List Bool} {A : Set α}

/-! ### `ZPP^NP` structure, collapse, and closure properties -/

/-- The complexity class `ZPP^NP` of problems decided by zero-error probabilistic polynomial-time
machines with access to an `NP` oracle on bit strings. -/
@[expose] def ZPPNP (enc : α ↪ List Bool) : Set (Set α) :=
  ⋃ O ∈ NP encBits, ZPPWithOracle O enc

/-- Membership characterization for `ZPP^NP`. -/
theorem mem_ZPPNP : A ∈ ZPPNP enc ↔ ∃ O ∈ NP encBits, A ∈ ZPPWithOracle O enc := by
  simp only [ZPPNP, Set.mem_iUnion, exists_prop]

/-- `ZPP^NP` is closed under complement. -/
private theorem compl_mem_ZPPNP (hA : A ∈ ZPPNP enc) : Aᶜ ∈ ZPPNP enc := by
  obtain ⟨O, hO, hAO⟩ := mem_ZPPNP.mp hA
  exact mem_ZPPNP.mpr ⟨O, hO, compl_mem_ZPPWithOracle hAO⟩

/-- `ZPP^NP` is closed under complement. -/
theorem compl_mem_ZPPNP_iff : Aᶜ ∈ ZPPNP enc ↔ A ∈ ZPPNP enc :=
  ⟨fun h => by simpa only [compl_compl] using compl_mem_ZPPNP h, compl_mem_ZPPNP⟩

/-- `ZPP^NP ⊆ Σ₂P ∩ Π₂P`. -/
theorem ZPPNP_subset_SigmaP_two_inter_PiP_two (enc : α ↪ List Bool) :
    ZPPNP enc ⊆ SigmaP 2 enc ∩ PiP 2 enc :=
  Set.iUnion₂_subset fun _ hO => ZPPWithOracle_subset_SigmaP_two_inter_PiP_two hO enc

/-- Polynomial-time many-one oracle reduction lifts `ZPP^O₁ ⊆ ZPP^O₂`. -/
theorem PolyTimeReducible.ZPPWithOracle_subset {O₁ O₂ : Set (List Bool)}
    (hO : PolyTimeReducible encBits encBits O₁ O₂) (enc : α ↪ List Bool) :
    ZPPWithOracle O₁ enc ⊆ ZPPWithOracle O₂ enc := fun _ ⟨p, V, hV, hdec⟩ =>
  ⟨p, V, hV.of_polyTimeReducible hO, hdec⟩

/-- By Cook–Levin, `ZPP^NP` collapses to `ZPP` with the single oracle `encCNF '' SAT`. -/
theorem ZPPNP_eq_ZPPWithOracle_image_SAT (enc : α ↪ List Bool) :
    ZPPNP enc = ZPPWithOracle (encCNF '' SAT) enc := by
  apply Set.Subset.antisymm
  · intro B hB
    obtain ⟨O, hO, hBO⟩ := mem_ZPPNP.mp hB
    obtain ⟨f, hf, hfO⟩ := CookLevin.SAT_npHard encBits O hO
    have henc : ComputableInPolyTime (fun w => encCNF (f w)) encBits encBits := hf.encoding_comp
    have hred : PolyTimeReducible encBits encBits O (encCNF '' SAT) :=
      ⟨fun w => encCNF (f w), henc, fun w => by
        rw [hfO w]
        exact ⟨fun h => ⟨f w, h, rfl⟩, fun ⟨_, h, he⟩ => encCNF.injective he ▸ h⟩⟩
    exact hred.ZPPWithOracle_subset enc hBO
  · exact Set.subset_biUnion_of_mem (u := fun O => ZPPWithOracle O enc) image_SAT_mem_NP

/-- `ZPP ⊆ ZPP^NP`. -/
theorem ZPP_subset_ZPPNP (enc : α ↪ List Bool) : ZPP enc ⊆ ZPPNP enc :=
  (ZPP_subset_ZPPWithOracle (encCNF '' SAT) enc).trans
    (ZPPNP_eq_ZPPWithOracle_image_SAT enc).superset

/-- `P ⊆ ZPP^NP`. -/
theorem P_subset_ZPPNP (enc : α ↪ List Bool) : P enc ⊆ ZPPNP enc :=
  ((P_subset_PWithOracle (encCNF '' SAT) enc).trans
    (PWithOracle_subset_ZPPWithOracle (encCNF '' SAT) enc)).trans
    (ZPPNP_eq_ZPPWithOracle_image_SAT enc).superset

/-- `ZPP^O` is closed under polynomial-time many-one reductions. -/
theorem PolyTimeReducible.mem_ZPPWithOracle {O : Set (List Bool)}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (hred : PolyTimeReducible encA encB A B) (hB : B ∈ ZPPWithOracle O encB) :
    A ∈ ZPPWithOracle O encA := by
  obtain ⟨f, hf, hiff⟩ := hred
  obtain ⟨p, V, hV, hdec⟩ := hB
  obtain ⟨P₁, hP₁⟩ := hf.exists_polynomial_eval_length_le p
  let coinLen (a : α) : ℕ := p.eval (encB (f a)).length
  let prepare (x : α × List Bool) : β × List Bool := (f x.1, x.2.take (coinLen x.1))
  have hprep : ComputableInPolyTime prepare (encProd encA encBits) (encProd encB encBits) := by
    realize_ppt [prepare, coinLen]
  refine ⟨P₁, fun x => V (prepare x), hV.preprocess hprep, fun a => ?_⟩
  constructor
  · intro r b hb
    have hlen : coinLen a ≤ P₁.eval (encA a).length := hP₁ a
    obtain ⟨u, hu⟩ : ∃ u : Fin (coinLen a) → Bool,
        List.ofFn u = (List.ofFn r).take (coinLen a) := by
      refine ⟨fun i => r ⟨i.val, Nat.lt_of_lt_of_le i.isLt hlen⟩, List.ext_getElem ?_ ?_⟩
      · simp only [List.length_ofFn, List.length_take]
        omega
      · intro i hi₁ hi₂
        simp only [List.getElem_ofFn, List.getElem_take]
    have hb' : V (f a, List.ofFn u) = some b := by
      simpa only [prepare, hu] using hb
    exact ((hdec (f a)).1 u b hb').trans (hiff a).symm
  · have hlen : coinLen a ≤ P₁.eval (encA a).length := hP₁ a
    have htake : acceptCount (fun x => (V (prepare x)).isSome) a (P₁.eval (encA a).length) =
        2 ^ (P₁.eval (encA a).length - coinLen a) *
          acceptCount (fun x => (V x).isSome) (f a) (coinLen a) := by
      simpa only [acceptCount, prepare] using
        BitString.card_filter_take hlen (fun w => (V (f a, w)).isSome = true)
    rw [htake]
    calc 2 ^ P₁.eval (encA a).length
        = 2 ^ (P₁.eval (encA a).length - coinLen a + coinLen a) := by
          rw [Nat.sub_add_cancel hlen]
      _ = 2 ^ (P₁.eval (encA a).length - coinLen a) * 2 ^ coinLen a := pow_add _ _ _
      _ ≤ 2 ^ (P₁.eval (encA a).length - coinLen a) *
            (2 * acceptCount (fun x => (V x).isSome) (f a) (coinLen a)) :=
          Nat.mul_le_mul_left _ (hdec (f a)).2
      _ = 2 * (2 ^ (P₁.eval (encA a).length - coinLen a) *
            acceptCount (fun x => (V x).isSome) (f a) (coinLen a)) := by ring

/-- `ZPP^NP` is closed under polynomial-time many-one reductions. -/
theorem PolyTimeReducible.mem_ZPPNP {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (hred : PolyTimeReducible encA encB A B) (hB : B ∈ ZPPNP encB) :
    A ∈ ZPPNP encA := by
  obtain ⟨O, hO, hBO⟩ := Cslib.Complexity.mem_ZPPNP.mp hB
  exact Cslib.Complexity.mem_ZPPNP.mpr ⟨O, hO, hred.mem_ZPPWithOracle hBO⟩

/-! ### Pairwise-independent isolation and round-halving combinatorics for Cai's proof -/

section CaiCombinatorics

/-- Clear denominators from a density equality `s.dens = (k : ℚ≥0)⁻¹`. -/
private theorem card_mul_eq_of_dens_eq_inv {ι : Type*} [Fintype ι] {s : Finset ι} {k : ℕ}
    (hk : 0 < k) (hι : 0 < Fintype.card ι) (hd : s.dens = (k : ℚ≥0)⁻¹) :
    s.card * k = Fintype.card ι := by
  rw [Finset.dens_eq_card_div_card] at hd
  have h1 : (k : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h2 : (Fintype.card ι : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hι.ne'
  have hq : (s.card : ℚ≥0) * k = Fintype.card ι := by
    calc (s.card : ℚ≥0) * k
        = ((s.card : ℚ≥0) / Fintype.card ι) * ((Fintype.card ι : ℚ≥0) * k) := by
          rw [← mul_assoc, div_mul_cancel₀ _ h2]
      _ = (k : ℚ≥0)⁻¹ * ((Fintype.card ι : ℚ≥0) * k) := by rw [hd]
      _ = Fintype.card ι := by rw [mul_left_comm, inv_mul_cancel₀ h1, mul_one]
  exact_mod_cast hq

/-- **Pairwise-independent subset isolation bound**: for any pairwise-independent hash family
`h : ι → X → Out`, subset `G ⊆ Y` of finite sets in `X`, and target `b₀ : Out`,
`#G * (|Out| - (#Y - 1)) * |ι| ≤ |Out|^2 * #{s : ι | ∃ y₀ ∈ G, {y ∈ Y | h s y = b₀} = {y₀}}`. -/
private theorem card_filter_exists_unique_mem_mul_le {ι X Out : Type*}
    [Fintype ι] [DecidableEq X] [Fintype Out] [DecidableEq Out]
    {h : ι → X → Out} (hh : IsPairwiseIndependentHash h)
    {G Y : Finset X} (hGY : G ⊆ Y) (b₀ : Out) :
    G.card * (Fintype.card Out - (Y.card - 1)) * Fintype.card ι ≤
      Fintype.card Out ^ 2 *
        #{s : ι | ∃ y₀ ∈ G, Y.filter (fun y => h s y = b₀) = {y₀}} := by
  classical
  let isoCell (y₀ : X) : Finset ι := univ.filter fun s => Y.filter (fun y => h s y = b₀) = {y₀}
  have hdisj : (G : Set X).PairwiseDisjoint isoCell := by
    intro y₁ _ y₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs₁ hs₂
    simp only [isoCell, mem_filter, mem_univ, true_and] at hs₁ hs₂
    exact hne (Finset.singleton_injective (hs₁.symm.trans hs₂))
  have hsum : #{s : ι | ∃ y₀ ∈ G, Y.filter (fun y => h s y = b₀) = {y₀}} =
      ∑ y₀ ∈ G, (isoCell y₀).card := by
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext s
    simp only [isoCell, mem_filter, mem_univ, true_and, mem_biUnion]
  have hper : ∀ y₀ ∈ G, (Fintype.card Out - (Y.card - 1)) * Fintype.card ι ≤
      Fintype.card Out ^ 2 * (isoCell y₀).card := by
    intro y₀ hy₀G
    have hy₀Y : y₀ ∈ Y := hGY hy₀G
    let hit : Finset ι := univ.filter fun s => h s y₀ = b₀
    let collide : Finset ι :=
      (Y.erase y₀).biUnion fun y => univ.filter fun s => h s y₀ = b₀ ∧ h s y = b₀
    have hsub : hit ⊆ isoCell y₀ ∪ collide := by
      intro s hs
      simp only [hit, mem_filter, mem_univ, true_and] at hs
      by_cases hc : s ∈ collide
      · exact mem_union_right _ hc
      · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ?_⟩)
        ext y
        simp only [mem_filter, mem_singleton]
        refine ⟨fun ⟨hyY, hsy⟩ => by_contra fun hne =>
            hc (mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨hne, hyY⟩,
              mem_filter.mpr ⟨mem_univ _, hs, hsy⟩⟩),
          fun h => h ▸ ⟨hy₀Y, hs⟩⟩
    have hpos : 0 < Fintype.card Out := Fintype.card_pos_iff.mpr ⟨b₀⟩
    have hι : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr (hh.nonempty y₀ b₀)
    have hhit_mul : hit.card * Fintype.card Out = Fintype.card ι :=
      card_mul_eq_of_dens_eq_inv hpos hι (hh.dens_filter_apply_eq y₀ b₀)
    have hpair_mul : ∀ y ∈ Y.erase y₀,
        #{s : ι | h s y₀ = b₀ ∧ h s y = b₀} * Fintype.card Out ^ 2 = Fintype.card ι := fun y hy =>
      card_mul_eq_of_dens_eq_inv (pow_pos hpos 2) hι
        (by simpa only [Nat.cast_pow] using
          hh.dens_filter_apply_eq_and_apply_eq (Finset.ne_of_mem_erase hy).symm b₀ b₀)
    have hcollide_mul : collide.card * Fintype.card Out ^ 2 ≤ (Y.card - 1) * Fintype.card ι := by
      calc collide.card * Fintype.card Out ^ 2
          ≤ (∑ y ∈ Y.erase y₀, #{s : ι | h s y₀ = b₀ ∧ h s y = b₀}) * Fintype.card Out ^ 2 :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
        _ = ∑ y ∈ Y.erase y₀, #{s : ι | h s y₀ = b₀ ∧ h s y = b₀} * Fintype.card Out ^ 2 :=
            Finset.sum_mul _ _ _
        _ = ∑ _y ∈ Y.erase y₀, Fintype.card ι := Finset.sum_congr rfl hpair_mul
        _ = (Y.card - 1) * Fintype.card ι := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hy₀Y]
    have hmul : Fintype.card Out * Fintype.card ι ≤
        Fintype.card Out ^ 2 * (isoCell y₀).card + (Y.card - 1) * Fintype.card ι := by
      calc Fintype.card Out * Fintype.card ι
          = hit.card * Fintype.card Out ^ 2 := by
            rw [← hhit_mul]
            ring
        _ ≤ ((isoCell y₀).card + collide.card) * Fintype.card Out ^ 2 :=
            Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
        _ = Fintype.card Out ^ 2 * (isoCell y₀).card + collide.card * Fintype.card Out ^ 2 := by
            ring
        _ ≤ Fintype.card Out ^ 2 * (isoCell y₀).card + (Y.card - 1) * Fintype.card ι :=
            Nat.add_le_add_left hcollide_mul _
    rw [Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.mpr hmul
  calc G.card * (Fintype.card Out - (Y.card - 1)) * Fintype.card ι
      = ∑ _y₀ ∈ G, (Fintype.card Out - (Y.card - 1)) * Fintype.card ι := by
          rw [Finset.sum_const, smul_eq_mul, mul_assoc]
    _ ≤ ∑ y₀ ∈ G, Fintype.card Out ^ 2 * (isoCell y₀).card := Finset.sum_le_sum hper
    _ = Fintype.card Out ^ 2 *
          #{s : ι | ∃ y₀ ∈ G, Y.filter (fun y => h s y = b₀) = {y₀}} := by
          rw [← Finset.mul_sum, hsum]

/-- In round `t ≤ m` with hash dimension `d + 1` (`t + d = m`), if `#Y ≤ 2 ^ d` and
`#G > 2 ^ (d - 1)` (`G ⊆ Y`), then at most `15 / 16` of affine hash seeds of length
`(d + 1) * m + (d + 1)` fail to isolate a unique `y₀ ∈ G` inside `Y`
(`hashZero (d + 1) m s y = true`). -/
private theorem card_filter_seed_not_isolates_le {m t d : ℕ} (htd : t + d = m)
    {G Y : Finset (BitString m)} (hGY : G ⊆ Y)
    (hY : 2 ^ t * Y.card ≤ 2 ^ m) (hG : 2 ^ m < 2 ^ (t + 1) * G.card) :
    16 * #{s : BitString ((d + 1) * m + (d + 1)) |
      ¬ ∃ y₀ ∈ G, Y.filter (fun y => hashZero (d + 1) m (List.ofFn s) (List.ofFn y) = true) =
        {y₀}} ≤ 15 * 2 ^ ((d + 1) * m + (d + 1)) := by
  let hFam : BitString ((d + 1) * m + (d + 1)) → BitString m → BitString (d + 1) :=
    fun s y => LinearHash.affineHash (LinearHash.affineSeedEquiv (d + 1) m s) y
  have hiso := card_filter_exists_unique_mem_mul_le
    ((LinearHash.isPairwiseIndependentHash_affineHash (d + 1) m).comp_seedEquiv
      (LinearHash.affineSeedEquiv (d + 1) m)) hGY (0 : BitString (d + 1))
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hiso
  let good : Finset (BitString ((d + 1) * m + (d + 1))) := univ.filter fun s =>
    ∃ y₀ ∈ G, Y.filter (fun y => hashZero (d + 1) m (List.ofFn s) (List.ofFn y) = true) = {y₀}
  have heq : good.card =
      #{s : BitString ((d + 1) * m + (d + 1)) |
        ∃ y₀ ∈ G, Y.filter (fun y => hFam s y = 0) = {y₀}} :=
    congrArg Finset.card (Finset.filter_congr fun s _ =>
      exists_congr fun _ => and_congr_right fun _ => by
        rw [Finset.filter_congr fun y _ => hashZero_ofFn s y])
  rw [← heq] at hiso
  have hcomp : good.card +
      #{s : BitString ((d + 1) * m + (d + 1)) |
        ¬ ∃ y₀ ∈ G, Y.filter (fun y => hashZero (d + 1) m (List.ofFn s) (List.ofFn y) = true) =
          {y₀}} = 2 ^ ((d + 1) * m + (d + 1)) := by
    rw [Finset.card_filter_add_card_filter_not, card_univ, BitString.card]
  have hgood_bound : 2 ^ ((d + 1) * m + (d + 1)) ≤ 16 * good.card := by
    rcases d with _ | d'
    · have htm : t = m := by omega
      rw [htm] at hY hG
      have hpos : 0 < 2 ^ m := pow_pos (by decide) _
      have hY1 : Y.card ≤ 1 := by nlinarith
      have hGpos : 0 < G.card := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hG
        exact Nat.not_lt_zero _ hG
      have hGYcard : G.card ≤ Y.card := Finset.card_le_card hGY
      have hG1 : G.card = 1 := by omega
      have hY1' : Y.card = 1 := by omega
      rw [hG1, hY1'] at hiso
      simp only [zero_add, pow_one, one_mul, Nat.sub_self, Nat.sub_zero] at hiso ⊢
      omega
    · have hm : 2 ^ m = 2 ^ t * (2 * 2 ^ d') := by
        rw [← htd, pow_add, show d' + 1 = 1 + d' from Nat.add_comm d' 1, pow_add, pow_one]
      have hm1 : 2 ^ m = 2 ^ (t + 1) * 2 ^ d' := by
        rw [← htd, pow_add, pow_add, pow_one]
        ring
      have hY_le : Y.card ≤ 2 * 2 ^ d' :=
        Nat.le_of_mul_le_mul_left (hm ▸ hY) (pow_pos (by decide) _)
      have hG_ge : 2 ^ d' + 1 ≤ G.card := Nat.lt_of_mul_lt_mul_left (hm1 ▸ hG)
      have hOut : 2 ^ (d' + 1 + 1) = 4 * 2 ^ d' := by
        rw [pow_add, pow_add]
        ring
      have hposd : 0 < 2 ^ d' := pow_pos (by decide) _
      have hsub : 2 * 2 ^ d' + 1 ≤ 2 ^ (d' + 1 + 1) - (Y.card - 1) := by
        rw [hOut]
        omega
      have hprod : 2 * (2 ^ d') ^ 2 ≤ G.card * (2 ^ (d' + 1 + 1) - (Y.card - 1)) :=
        (show 2 * (2 ^ d') ^ 2 ≤ (2 ^ d' + 1) * (2 * 2 ^ d' + 1) by nlinarith).trans
          (Nat.mul_le_mul hG_ge hsub)
      have hmul : (2 ^ (d' + 1 + 1)) ^ 2 * 2 ^ ((d' + 1 + 1) * m + (d' + 1 + 1)) ≤
          (2 ^ (d' + 1 + 1)) ^ 2 * (16 * good.card) := by
        calc (2 ^ (d' + 1 + 1)) ^ 2 * 2 ^ ((d' + 1 + 1) * m + (d' + 1 + 1))
            = (16 * (2 ^ d') ^ 2) * 2 ^ ((d' + 1 + 1) * m + (d' + 1 + 1)) := by
              rw [hOut]
              ring
          _ ≤ (16 * (2 * (2 ^ d') ^ 2)) * 2 ^ ((d' + 1 + 1) * m + (d' + 1 + 1)) := by
              have : (2 ^ d') ^ 2 ≤ 2 * (2 ^ d') ^ 2 := Nat.le_mul_of_pos_left _ (by decide)
              gcongr
          _ ≤ 16 * (G.card * (2 ^ (d' + 1 + 1) - (Y.card - 1))) *
                2 ^ ((d' + 1 + 1) * m + (d' + 1 + 1)) := by gcongr
          _ = 16 * (G.card * (2 ^ (d' + 1 + 1) - (Y.card - 1)) *
                2 ^ ((d' + 1 + 1) * m + (d' + 1 + 1))) := by ring
          _ ≤ 16 * ((2 ^ (d' + 1 + 1)) ^ 2 * good.card) := Nat.mul_le_mul_left 16 hiso
          _ = (2 ^ (d' + 1 + 1)) ^ 2 * (16 * good.card) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (pow_pos (pow_pos (by decide) _) _)
  omega

/-- Arithmetic union bound: across all `m + 1` rounds and all `2 ^ mZ` candidate NO witnesses,
`k = 16 * (m + mZ + 4)` trials with per-trial error `15 / 16` give total failure fraction at most
`1 / 16`. -/
private theorem cai_union_arith (m mZ : ℕ) :
    16 * (m + 1) * 2 ^ mZ * 15 ^ (16 * (m + mZ + 4)) ≤ 16 ^ (16 * (m + mZ + 4)) := by
  have hm : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self (n := m)
  have h16 : 2 * 15 ^ 16 ≤ 16 ^ 16 := by decide
  have hpow : (2 * 15 ^ 16) ^ (m + mZ + 4) ≤ (16 ^ 16) ^ (m + mZ + 4) :=
    Nat.pow_le_pow_left h16 (m + mZ + 4)
  have hlhs : 16 * (m + 1) * 2 ^ mZ * 15 ^ (16 * (m + mZ + 4)) ≤
      (2 * 15 ^ 16) ^ (m + mZ + 4) := by
    calc 16 * (m + 1) * 2 ^ mZ * 15 ^ (16 * (m + mZ + 4))
        ≤ 16 * 2 ^ m * 2 ^ mZ * 15 ^ (16 * (m + mZ + 4)) := by gcongr
      _ = 2 ^ (m + mZ + 4) * (15 ^ 16) ^ (m + mZ + 4) := by
          rw [pow_add, pow_add, show (2 : ℕ) ^ 4 = 16 from by decide, ← pow_mul]
          ring
      _ = (2 * 15 ^ 16) ^ (m + mZ + 4) := by rw [← mul_pow]
  refine hlhs.trans (hpow.trans_eq ?_)
  rw [← pow_mul]

end CaiCombinatorics

/-! ### Oracle language `caiOracle` in `NP` and deterministic `WordQueryComp` algorithm -/

section CaiAlgorithm

/-- Query submitted by Cai's algorithm to the `NP` oracle:
- when `isZ = false`, checks `∃ y : List Bool` of length `lenY` extending `prefixBits`, satisfying
  `hashZero hashDim lenY hashSeed y = true`, and satisfying `V_raw (instWord, y ++ z) = true` for
  all `z ∈ sideList`;
- when `isZ = true`, checks `∃ z : List Bool` of length `lenZ` extending `prefixBits`, satisfying
  `V_raw (instWord, y ++ z) = false` for all `y ∈ sideList`. -/
private structure CaiOracleQuery where
  isZ : Bool
  instWord : List Bool
  lenY : ℕ
  lenZ : ℕ
  hashDim : ℕ
  hashSeed : List Bool
  sideList : List (List Bool)
  prefixBits : List Bool
  deriving DecidableEq

private enc_structure encCaiOracleQuery : CaiOracleQuery where
  isZ : encBool, instWord : encBits, lenY : encUnary, lenZ : encUnary,
  hashDim : encUnary, hashSeed : encBits, sideList : (encList encBits), prefixBits : encBits

/-- Total decoder for `CaiOracleQuery`. -/
private def caiQueryFromTuple :
    Bool × List Bool × ℕ × ℕ × ℕ × List Bool × List (List Bool) × List Bool → CaiOracleQuery
  | (isZ, instWord, lenY, lenZ, hashDim, hashSeed, sideList, prefixBits) =>
    ⟨isZ, instWord, lenY, lenZ, hashDim, hashSeed, sideList, prefixBits⟩

private def caiQueryToTuple (q : CaiOracleQuery) :
    Bool × List Bool × ℕ × ℕ × ℕ × List Bool × List (List Bool) × List Bool :=
  (q.isZ, q.instWord, q.lenY, q.lenZ, q.hashDim, q.hashSeed, q.sideList, q.prefixBits)

private def caiQueryDecoder : Decoder encCaiOracleQuery :=
  Decoder.map
    (Decoder.pair Decoder.bool (Decoder.pair Decoder.bits (Decoder.pair Decoder.unary
      (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary
        (Decoder.pair Decoder.bits (Decoder.pair (Decoder.list Decoder.bits) Decoder.bits)))))))
    caiQueryFromTuple caiQueryToTuple (fun _ => rfl) fun t => by
      rcases t with ⟨isZ, instWord, lenY, lenZ, hashDim, hashSeed, sideList, prefixBits⟩
      rw [encCaiOracleQuery_apply]
      rfl

/-- Parameter bundle passed to `List.map` when encoding signed verifier queries for
`caiOracle_mem_NPWithOracle`. -/
private structure CaiSideCtx where
  isZ : Bool
  instWord : List Bool
  cand : List Bool

private enc_structure encCaiSideCtx : CaiSideCtx where
  isZ : encBool, instWord : encBits, cand : encBits

/-- Proposition decided by the `NP^O` oracle language `caiOracle V_raw`. -/
private def caiQueryHolds (V_raw : List Bool × List Bool → Bool) (q : CaiOracleQuery) : Prop :=
  if q.isZ then
    ∃ z : List Bool, z.length = q.lenZ ∧ q.prefixBits <+: z ∧
      ∀ y ∈ q.sideList, V_raw (q.instWord, y ++ z) = false
  else
    ∃ y : List Bool, y.length = q.lenY ∧ q.prefixBits <+: y ∧
      hashZero q.hashDim q.lenY q.hashSeed y = true ∧
      ∀ z ∈ q.sideList, V_raw (q.instWord, y ++ z) = true

private def caiOracle (V_raw : List Bool × List Bool → Bool) : Set (List Bool) :=
  encCaiOracleQuery '' {q : CaiOracleQuery | caiQueryHolds V_raw q}

private def caiBadWord (ctx : CaiSideCtx) (u : List Bool) : List Bool :=
  [ctx.isZ] ++
    encProd encBits encBits (ctx.instWord, if ctx.isZ then u ++ ctx.cand else ctx.cand ++ u)

private def caiOracleLocalOk (x : List Bool × List Bool) : Bool :=
  let q := caiQueryDecoder.decode x.1
  let cand := x.2.take (if q.isZ then q.lenZ else q.lenY)
  (encCaiOracleQuery q == x.1) && decide (q.prefixBits.length ≤ cand.length) &&
    (cand.take q.prefixBits.length == q.prefixBits) &&
    (q.isZ || hashZero q.hashDim q.lenY q.hashSeed cand)

private def caiOracleBadWords (x : List Bool × List Bool) : List (List Bool) :=
  let q := caiQueryDecoder.decode x.1
  q.sideList.map
    (caiBadWord ⟨q.isZ, q.instWord, x.2.take (if q.isZ then q.lenZ else q.lenY)⟩)

open Classical in
private noncomputable def caiOracleRawVer (signedG : Set (List Bool))
    (x : List Bool × List Bool) : Bool :=
  caiOracleLocalOk x && !((caiOracleBadWords x).any fun w => decide (w ∈ signedG))

private theorem computableInPolyTimeWithOracle_caiOracleRawVer (signedG : Set (List Bool)) :
    ComputableInPolyTimeWithOracle signedG (caiOracleRawVer signedG)
      (encProd encBits encBits) encBool := by
  have _ := caiQueryDecoder.computableInPolyTime
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ × List Bool × List Bool =>
      hashZero p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encBits encBits))) encBool :=
    computableInPolyTime_hashZero (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt)
  have _ : ComputableInPolyTime (fun q : CaiOracleQuery => encCaiOracleQuery q)
      encCaiOracleQuery encBits :=
    ComputableInPolyTime.id'.encoding_comp
  have hlocal : ComputableInPolyTime caiOracleLocalOk (encProd encBits encBits) encBool := by
    realize_ppt [caiOracleLocalOk]
  have hbadList : ComputableInPolyTime caiOracleBadWords
      (encProd encBits encBits) (encList encBits) := by
    realize_ppt [caiOracleBadWords, caiBadWord]
  have hany := (computableInPolyTimeWithOracle_any_mem signedG).preprocess hbadList
  have hmapped := hany.map_with (g := fun x b => caiOracleLocalOk x && !b) (by realize_ppt)
  have hfn_eq : (fun a => caiOracleLocalOk a && !((caiOracleBadWords a).any fun word =>
      @decide (word ∈ signedG) (Classical.propDecidable _))) = caiOracleRawVer signedG := by
    funext x
    dsimp only [caiOracleRawVer]
  exact hfn_eq ▸ hmapped

private theorem targetLen_le_length_encCaiOracleQuery (q : CaiOracleQuery) :
    (if q.isZ then q.lenZ else q.lenY) ≤ (encCaiOracleQuery q).length := by
  cases q.isZ
  · simpa only [Bool.false_eq_true, ↓reduceIte, encUnary_apply, List.length_replicate] using
      encCaiOracleQuery_lenY_length_le q
  · simpa only [↓reduceIte, encUnary_apply, List.length_replicate] using
      encCaiOracleQuery_lenZ_length_le q

open Classical in
private theorem interpret_queryBit_encCaiOracleQuery {V_raw : List Bool × List Bool → Bool}
    (q : CaiOracleQuery) :
    OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (queryBit (encCaiOracleQuery q)) =
      decide (q ∈ {q' : CaiOracleQuery | caiQueryHolds V_raw q'}) := by
  rw [interpret_queryBit, caiOracle, encCaiOracleQuery.injective.mem_set_image]

private theorem caiOracle_verifier_spec {g : List Bool → Bool} {signedG : Set (List Bool)}
    (hcons_signedG : ∀ (b : Bool) (u : List Bool), ([b] ++ u) ∈ signedG ↔ g u = b)
    (w : List Bool) :
    w ∈ caiOracle (fun p => g (encProd encBits encBits p)) ↔
      ∃ cert : List Bool, cert.length = w.length ∧ caiOracleRawVer signedG (w, cert) = true := by
  classical
  let V_raw : List Bool × List Bool → Bool := fun p => g (encProd encBits encBits p)
  constructor
  · rintro ⟨q, hqHolds, rfl⟩
    have hlenY_le : q.lenY ≤ (encCaiOracleQuery q).length := by
      simpa only [encUnary_apply, List.length_replicate] using encCaiOracleQuery_lenY_length_le q
    have hlenZ_le : q.lenZ ≤ (encCaiOracleQuery q).length := by
      simpa only [encUnary_apply, List.length_replicate] using encCaiOracleQuery_lenZ_length_le q
    have hpad : ∀ {n : ℕ} {v : List Bool}, n ≤ (encCaiOracleQuery q).length →
        v.length = n → q.prefixBits <+: v →
        ∃ pad : List Bool, pad.length = (encCaiOracleQuery q).length ∧ pad.take n = v ∧
          q.prefixBits.length ≤ v.length ∧ v.take q.prefixBits.length = q.prefixBits := by
      intro n v hle hvLen hvPref
      refine ⟨v ++ List.replicate ((encCaiOracleQuery q).length - n) false, ?_,
        by simp only [← hvLen, List.take_left], hvPref.length_le, ?_⟩
      · simp only [List.length_append, List.length_replicate, hvLen]
        exact Nat.add_sub_of_le hle
      · obtain ⟨t, rfl⟩ := hvPref
        simp only [List.take_left]
    by_cases hzf : q.isZ = false
    · simp only [Set.mem_ofPred_eq, caiQueryHolds, hzf, Bool.false_eq_true, ↓reduceIte] at hqHolds
      obtain ⟨y, hyLen, hyPref, hyHash, hyAll⟩ := hqHolds
      obtain ⟨pad, hpadLen, htake, hpLen, hpTake⟩ := hpad hlenY_le hyLen hyPref
      refine ⟨pad, hpadLen, ?_⟩
      dsimp only [caiOracleRawVer, caiOracleLocalOk, caiOracleBadWords]
      simp only [caiQueryDecoder.decode_enc, hzf, Bool.false_eq_true, ↓reduceIte, htake,
        Bool.and_eq_true, beq_self_eq_true, decide_eq_true_eq, hpLen, hpTake, true_and,
        Bool.false_or, hyHash, Bool.not_eq_true', List.any_eq_false, List.mem_map,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      intro u hu
      simp only [caiBadWord, Bool.false_eq_true, ↓reduceIte, hcons_signedG]
      rw [hyAll u hu]
      exact Bool.false_ne_true.symm
    · have hzt : q.isZ = true := Bool.eq_true_of_not_eq_false hzf
      simp only [Set.mem_ofPred_eq, caiQueryHolds, hzt, ↓reduceIte] at hqHolds
      obtain ⟨z, hzLen, hzPref, hzAll⟩ := hqHolds
      obtain ⟨pad, hpadLen, htake, hpLen, hpTake⟩ := hpad hlenZ_le hzLen hzPref
      refine ⟨pad, hpadLen, ?_⟩
      dsimp only [caiOracleRawVer, caiOracleLocalOk, caiOracleBadWords]
      simp only [caiQueryDecoder.decode_enc, hzt, ↓reduceIte, htake, Bool.and_eq_true,
        beq_self_eq_true, decide_eq_true_eq, hpLen, hpTake, true_and, Bool.true_or,
        Bool.not_eq_true', List.any_eq_false, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      intro u hu
      simp only [caiBadWord, ↓reduceIte, hcons_signedG]
      rw [hzAll u hu]
      exact Bool.false_ne_true
  · rintro ⟨cert, hcertLen, hver⟩
    dsimp only [caiOracleRawVer, caiOracleLocalOk, caiOracleBadWords] at hver
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
      List.any_eq_false, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] at hver
    rcases hver with ⟨⟨⟨⟨hqEnc, hpLen⟩, hpTake⟩, hhz⟩, hnoBad⟩
    set q := caiQueryDecoder.decode w
    have hlenY_le : q.lenY ≤ w.length := by
      rw [← hqEnc]
      simpa only [encUnary_apply, List.length_replicate] using encCaiOracleQuery_lenY_length_le q
    have hlenZ_le : q.lenZ ≤ w.length := by
      rw [← hqEnc]
      simpa only [encUnary_apply, List.length_replicate] using encCaiOracleQuery_lenZ_length_le q
    refine ⟨q, ?_, hqEnc⟩
    by_cases hzf : q.isZ = false
    · simp only [Set.mem_ofPred_eq, caiQueryHolds, hzf, Bool.false_eq_true, ↓reduceIte,
        Bool.false_or] at hpTake hhz hnoBad ⊢
      refine ⟨cert.take q.lenY, by rw [List.length_take, hcertLen, Nat.min_eq_left hlenY_le],
        hpTake ▸ List.take_prefix _ _, hhz, fun u hu => ?_⟩
      have hnb := hnoBad u hu
      simp only [caiBadWord, Bool.false_eq_true, ↓reduceIte, hcons_signedG] at hnb
      exact Bool.eq_true_of_not_eq_false hnb
    · have hzt : q.isZ = true := Bool.eq_true_of_not_eq_false hzf
      simp only [Set.mem_ofPred_eq, caiQueryHolds, hzt, ↓reduceIte] at hpTake hnoBad ⊢
      refine ⟨cert.take q.lenZ, by rw [List.length_take, hcertLen, Nat.min_eq_left hlenZ_le],
        hpTake ▸ List.take_prefix _ _, fun u hu => ?_⟩
      have hnb := hnoBad u hu
      simp only [caiBadWord, ↓reduceIte, hcons_signedG] at hnb
      exact Bool.eq_false_iff.mpr hnb

private theorem caiOracle_mem_NPWithOracle {O : Set (List Bool)} {g : List Bool → Bool}
    (hg : ComputableInPolyTimeWithOracle O g encBits encBool) :
    caiOracle (fun p => g (encProd encBits encBits p)) ∈ NPWithOracle O encBits := by
  let signedG : Set (List Bool) :=
    {w | (!w.isEmpty && (g w.tail == w.headD false)) = true}
  have hsignedG : signedG ∈ PWithOracle O encBits :=
    ⟨_, (hg.preprocess (ComputableInPolyTime.tail (encA := encBool) (encL := encBits))).map_with
      (g := fun w b => !w.isEmpty && (b == w.headD false)) (by realize_ppt),
      fun _ => Iff.rfl⟩
  have hcons_signedG : ∀ (b : Bool) (u : List Bool), ([b] ++ u) ∈ signedG ↔ g u = b := by
    intro b u
    simp only [signedG, Set.mem_ofPred_eq, List.singleton_append, List.isEmpty_cons,
      Bool.not_false, List.tail_cons, List.headD_cons, Bool.true_and, beq_iff_eq]
  have hNP_signed :
      caiOracle (fun p => g (encProd encBits encBits p)) ∈ NPWithOracle signedG encBits :=
    mem_NPWithOracle.2 ⟨Polynomial.X, caiOracleRawVer signedG,
      computableInPolyTimeWithOracle_caiOracleRawVer signedG,
      fun w => by
        simpa only [encBits_apply, Polynomial.eval_X] using caiOracle_verifier_spec hcons_signedG w⟩
  exact NPWithOracle_subset_of_mem_PWithOracle hsignedG encBits hNP_signed

/-! #### Prefix witness extraction via oracle self-reduction -/

private def extractStepProgram (q₀ : CaiOracleQuery) (pref : List Bool) :
    WordQueryComp Unit (List Bool) :=
  (fun b => pref ++ [b]) <$> queryBit (encCaiOracleQuery { q₀ with prefixBits := pref ++ [true] })

private def extractBitsProgram (q₀ : CaiOracleQuery) : WordQueryComp Unit (List Bool) :=
  OracleComp.iterate (if q₀.isZ then q₀.lenZ else q₀.lenY) (extractStepProgram q₀) []

private theorem isOraclePPTOn_extractStepProgram :
    IsOraclePPTOn (encProd encCaiOracleQuery encBits) encBits
      (fun pair : CaiOracleQuery × List Bool =>
        OracleComp.interpret ProbOracleComp.query (extractStepProgram pair.1 pair.2)) := by
  have _ : IsOraclePPTOn encBits encBool
      (fun w => OracleComp.interpret ProbOracleComp.query (queryBit w)) :=
    isOraclePPTOn_queryBit .id'
  simp only [extractStepProgram, OracleComp.interpret_map]
  realize_ppt

private theorem isOraclePPTOn_extractBitsProgram :
    IsOraclePPTOn encCaiOracleQuery encBits
        (fun q₀ => OracleComp.interpret ProbOracleComp.query (extractBitsProgram q₀)) ∧
      ∀ q₀ w, w ∈ OracleComp.support
          (OracleComp.interpret ProbOracleComp.query (extractBitsProgram q₀)) →
        w.length = if q₀.isZ then q₀.lenZ else q₀.lenY := by
  have hcount : ComputableInPolyTime (fun q₀ : CaiOracleQuery =>
      if q₀.isZ then q₀.lenZ else q₀.lenY) encCaiOracleQuery encUnary := by fun_prop
  have hsize : PolyBounded (fun q₀ => (encCaiOracleQuery q₀).length)
      (fun q₀ => (encCaiOracleQuery q₀).length) := PolyBounded.self
  have hit := IsOraclePPTOn.iterateWith_spec (input := encCaiOracleQuery)
    (stateEncoding := encBits)
    (count := fun q₀ => if q₀.isZ then q₀.lenZ else q₀.lenY)
    (initial := fun _ => [])
    (step := fun q₀ pref =>
      OracleComp.interpret ProbOracleComp.query (extractStepProgram q₀ pref))
    hcount (ComputableInPolyTime.const []) isOraclePPTOn_extractStepProgram
    (fun _ i pref => pref.length = i) (fun _ => rfl)
    (fun q₀ i pref _ hinv next hnext => by
      supp_cases hnext [extractStepProgram, OracleComp.interpret_map]
      simp only [List.length_append, List.length_singleton, hinv])
    hsize
    (fun q₀ i pref hi hinv => by
      simpa only [encBits_apply, hinv] using
        hi.trans (targetLen_le_length_encCaiOracleQuery q₀))
  refine ⟨?_, ?_⟩
  · simpa only [extractBitsProgram, OracleComp.interpret_iterate] using hit.1
  · intro q₀ w hw
    rw [extractBitsProgram, OracleComp.interpret_iterate] at hw
    exact hit.2 q₀ w hw

private theorem prefix_append_bool_of_lt {pref w : List Bool}
    (hpw : pref <+: w) (hlt : pref.length < w.length) :
    pref ++ [true] <+: w ∨ pref ++ [false] <+: w := by
  obtain ⟨t, ht⟩ := hpw
  have htne : t ≠ [] := by
    intro hnil
    rw [hnil, List.append_nil] at ht
    exact (Nat.ne_of_lt hlt) (congrArg List.length ht)
  rcases List.exists_cons_of_ne_nil htne with ⟨hd, tl, hdtl⟩
  have happ : pref ++ [hd] <+: w := ⟨tl, by
    rw [← ht, hdtl]
    simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
  cases hd
  · exact Or.inr happ
  · exact Or.inl happ

private theorem interpret_extractBitsProgram {V_raw : List Bool × List Bool → Bool}
    {q₀ : CaiOracleQuery}
    (hq₀ : { q₀ with prefixBits := [] } ∈ encCaiOracleQuery ⁻¹' caiOracle V_raw) :
    let w := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (extractBitsProgram q₀)
    w.length = (if q₀.isZ then q₀.lenZ else q₀.lenY) ∧
      { q₀ with prefixBits := w } ∈ encCaiOracleQuery ⁻¹' caiOracle V_raw := by
  classical
  let targetLen := if q₀.isZ then q₀.lenZ else q₀.lenY
  have hstep : ∀ pref : List Bool,
      ({ q₀ with prefixBits := pref } ∈ encCaiOracleQuery ⁻¹' caiOracle V_raw ∧
        pref.length < targetLen) →
      let pref' := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (extractStepProgram q₀ pref)
      pref'.length = pref.length + 1 ∧
        { q₀ with prefixBits := pref' } ∈ encCaiOracleQuery ⁻¹' caiOracle V_raw := by
    intro pref ⟨hmem, hlt⟩
    simp only [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image,
      Set.mem_ofPred_eq, caiQueryHolds] at hmem
    dsimp only [extractStepProgram]
    rw [OracleComp.interpret_map]
    simp only [Functor.map, interpret_queryBit_encCaiOracleQuery]
    constructor
    · simp only [List.length_append, List.length_singleton]
    · simp only [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image]
      by_cases htrue : { q₀ with prefixBits := pref ++ [true] } ∈
          {q : CaiOracleQuery | caiQueryHolds V_raw q}
      · rw [decide_eq_true htrue]
        exact htrue
      · rw [decide_eq_false htrue]
        simp only [Set.mem_ofPred_eq, caiQueryHolds]
        by_cases hzf : q₀.isZ = false
        · simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
          obtain ⟨y, hyLen, hyPref, hyHash, hyAll⟩ := hmem
          rcases prefix_append_bool_of_lt hyPref (by
              simp only [targetLen, hzf, Bool.false_eq_true, ↓reduceIte] at hlt
              omega) with hpt | hpf
          · refine absurd ?_ htrue
            simp only [Set.mem_ofPred_eq, caiQueryHolds, hzf, Bool.false_eq_true, ↓reduceIte]
            exact ⟨y, hyLen, hpt, hyHash, hyAll⟩
          · exact ⟨y, hyLen, hpf, hyHash, hyAll⟩
        · have hzt : q₀.isZ = true := Bool.eq_true_of_not_eq_false hzf
          simp only [hzt, ↓reduceIte] at hmem ⊢
          obtain ⟨z, hzLen, hzPref, hzAll⟩ := hmem
          rcases prefix_append_bool_of_lt hzPref (by
              simp only [targetLen, hzt, ↓reduceIte] at hlt
              omega) with hpt | hpf
          · refine absurd ?_ htrue
            simp only [Set.mem_ofPred_eq, caiQueryHolds, hzt, ↓reduceIte]
            exact ⟨z, hzLen, hpt, hzAll⟩
          · exact ⟨z, hzLen, hpf, hzAll⟩
  have hind : ∀ i ≤ targetLen,
      let pref := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (OracleComp.iterate i (extractStepProgram q₀) [])
      pref.length = i ∧ { q₀ with prefixBits := pref } ∈ encCaiOracleQuery ⁻¹' caiOracle V_raw := by
    intro i hi
    induction i with
    | zero => exact ⟨rfl, hq₀⟩
    | succ i ih =>
      obtain ⟨hlen, hmem⟩ := ih (Nat.le_of_succ_le hi)
      rw [OracleComp.interpret_id_iterate, Function.iterate_succ_apply',
        ← OracleComp.interpret_id_iterate]
      have hlt : (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
          (OracleComp.iterate i (extractStepProgram q₀) [])).length < targetLen := by
        rw [hlen]
        exact Nat.lt_of_succ_le hi
      have hres := hstep _ ⟨hmem, hlt⟩
      simpa only [hlen] using hres
  have hfin := hind targetLen le_rfl
  simpa only [extractBitsProgram] using hfin

/-! #### Inner loop building the trial sample list `T_t` -/

private structure CaiTrialInput where
  instWord : List Bool
  lenY : ℕ
  lenZ : ℕ
  hashDim : ℕ
  seedStride : ℕ
  numTrials : ℕ
  sideList : List (List Bool)
  roundCoins : List Bool
  deriving DecidableEq

private enc_structure encCaiTrialInput : CaiTrialInput where
  instWord : encBits, lenY : encUnary, lenZ : encUnary, hashDim : encUnary,
  seedStride : encUnary, numTrials : encUnary, sideList : (encList encBits),
  roundCoins : encBits

private structure CaiTrialState where
  trialIdx : ℕ
  found : List (List Bool)
  deriving DecidableEq

private enc_structure encCaiTrialState : CaiTrialState where
  trialIdx : encUnary, found : (encList encBits)

private def trialSeedQuery (inp : CaiTrialInput) (i : ℕ) : CaiOracleQuery :=
  let seedSlice := (BitString.listBlock inp.seedStride inp.roundCoins i).take
    (inp.hashDim * inp.lenY + inp.hashDim)
  ⟨false, inp.instWord, inp.lenY, inp.lenZ, inp.hashDim, seedSlice, inp.sideList, []⟩

private def caiTrialStepProgram (inp : CaiTrialInput) (st : CaiTrialState) :
    WordQueryComp Unit CaiTrialState := do
  let q := trialSeedQuery inp st.trialIdx
  let hit ← queryBit (encCaiOracleQuery q)
  if hit then
    (fun y => ⟨st.trialIdx + 1, st.found ++ [y]⟩) <$> extractBitsProgram q
  else
    pure ⟨st.trialIdx + 1, st.found⟩

private def buildTrialListProgram (inp : CaiTrialInput) : WordQueryComp Unit CaiTrialState :=
  OracleComp.iterate inp.numTrials (caiTrialStepProgram inp) ⟨0, []⟩

private theorem isOraclePPTOn_caiTrialStepProgram :
    IsOraclePPTOn (encProd encCaiTrialInput encCaiTrialState) encCaiTrialState
      (fun pair : CaiTrialInput × CaiTrialState =>
        OracleComp.interpret ProbOracleComp.query (caiTrialStepProgram pair.1 pair.2)) := by
  have _ : IsOraclePPTOn encBits encBool
      (fun w => OracleComp.interpret ProbOracleComp.query (queryBit w)) :=
    isOraclePPTOn_queryBit .id'
  have _ := isOraclePPTOn_extractBitsProgram.1
  have hprog : IsOraclePPTOn (encProd encCaiTrialInput encCaiTrialState) encCaiTrialState
      (fun pair : CaiTrialInput × CaiTrialState => do
        let q := trialSeedQuery pair.1 pair.2.trialIdx
        let hit ← OracleComp.interpret ProbOracleComp.query (queryBit (encCaiOracleQuery q))
        if hit then
          (fun y => CaiTrialState.mk (pair.2.trialIdx + 1) (pair.2.found ++ [y])) <$>
            OracleComp.interpret ProbOracleComp.query (extractBitsProgram q)
        else
          pure ⟨pair.2.trialIdx + 1, pair.2.found⟩) := by
    realize_ppt [trialSeedQuery, BitString.listBlock]
  refine hprog.congr fun pair _ _ _ => congrArg (fun prog => ProbOracleComp.runWith _ prog _) ?_
  simp only [caiTrialStepProgram, OracleComp.interpret_bind]
  congr 1
  funext b
  split_ifs <;> simp only [OracleComp.interpret_map, OracleComp.interpret_pure]

private theorem isOraclePPTOn_buildTrialListProgram :
    IsOraclePPTOn encCaiTrialInput encCaiTrialState
        (fun inp => OracleComp.interpret ProbOracleComp.query (buildTrialListProgram inp)) ∧
      ∀ inp st, st ∈ OracleComp.support
          (OracleComp.interpret ProbOracleComp.query (buildTrialListProgram inp)) →
        st.trialIdx = inp.numTrials ∧ st.found.length ≤ inp.numTrials ∧
          ∀ y ∈ st.found, y.length = inp.lenY := by
  have hcount : ComputableInPolyTime (fun inp : CaiTrialInput => inp.numTrials)
      encCaiTrialInput encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun _ : CaiTrialInput => CaiTrialState.mk 0 [])
      encCaiTrialInput encCaiTrialState := by fun_prop
  have hsize : PolyBounded (fun inp => (encCaiTrialInput inp).length)
      (fun inp => 2 * (encCaiTrialInput inp).length + 10 +
        (encCaiTrialInput inp).length * (2 * (encCaiTrialInput inp).length + 1)) := by
    growth_poly
  have hit := IsOraclePPTOn.iterateWith_spec (input := encCaiTrialInput)
    (stateEncoding := encCaiTrialState)
    (count := fun inp => inp.numTrials)
    (initial := fun _ => ⟨0, []⟩)
    (step := fun inp st => OracleComp.interpret ProbOracleComp.query (caiTrialStepProgram inp st))
    hcount hinit isOraclePPTOn_caiTrialStepProgram
    (fun inp i st => st.trialIdx = i ∧ st.found.length ≤ i ∧ ∀ y ∈ st.found, y.length = inp.lenY)
    (fun _ => ⟨rfl, Nat.zero_le _, fun _ hy => nomatch hy⟩)
    (fun inp i st _ ⟨hidx, hlen, hy⟩ next hnext => by
      supp_cases hnext [caiTrialStepProgram, OracleComp.interpret_bind] with ⟨b, -, hb⟩
      cases b
      · supp_cases hb [Bool.false_eq_true, OracleComp.interpret_pure]
        exact ⟨by simp only [hidx], by simpa only using hlen.trans (Nat.le_succ i), hy⟩
      · supp_cases hb [OracleComp.interpret_map] with ⟨y, hySup, rfl⟩
        have hyLen := isOraclePPTOn_extractBitsProgram.2 (trialSeedQuery inp st.trialIdx) y hySup
        simp only [trialSeedQuery, Bool.false_eq_true, ↓reduceIte] at hyLen
        refine ⟨by simp only [hidx], ?_, fun w hw => ?_⟩
        · simp only [List.length_append, List.length_singleton]
          omega
        · rcases List.mem_append.mp hw with hw' | hw'
          · exact hy w hw'
          · rw [List.mem_singleton.mp hw']
            exact hyLen)
    hsize
    (fun inp i st hi ⟨hidx, hlen, hy⟩ => by
      have hnum_le : inp.numTrials ≤ (encCaiTrialInput inp).length := by
        simpa only [encUnary_apply, List.length_replicate] using
          encCaiTrialInput_numTrials_length_le inp
      have hlenY_le : inp.lenY ≤ (encCaiTrialInput inp).length := by
        simpa only [encUnary_apply, List.length_replicate] using
          encCaiTrialInput_lenY_length_le inp
      have hfound_len : (encList encBits st.found).length ≤
          (encCaiTrialInput inp).length * (2 * (encCaiTrialInput inp).length + 1) := by
        have h1 := length_encList_le encBits st.found (b := inp.lenY) fun y hy' =>
          by simp only [encBits_apply, hy y hy', le_rfl]
        exact h1.trans (Nat.mul_le_mul (hlen.trans (hi.trans hnum_le)) (by omega))
      simp only [encCaiTrialState_apply, encCaiTrialStateFields, length_encProd,
        encUnary_apply, List.length_replicate, hidx]
      omega)
  refine ⟨?_, ?_⟩
  · simpa only [buildTrialListProgram, OracleComp.interpret_iterate] using hit.1
  · intro inp st hst
    rw [buildTrialListProgram, OracleComp.interpret_iterate] at hst
    exact hit.2 inp st hst

/-! #### Outer round loop and complete Cai program -/

private structure CaiRoundInput where
  instWord : List Bool
  lenY : ℕ
  lenZ : ℕ
  numTrials : ℕ
  seedStride : ℕ
  coins : List Bool
  deriving DecidableEq

private enc_structure encCaiRoundInput : CaiRoundInput where
  instWord : encBits, lenY : encUnary, lenZ : encUnary,
  numTrials : encUnary, seedStride : encUnary, coins : encBits

private structure CaiRoundState where
  roundIdx : ℕ
  result : Option Bool
  sideZ : List (List Bool)
  deriving DecidableEq

private enc_structure encCaiRoundState : CaiRoundState where
  roundIdx : encUnary, result : (encOption encBool), sideZ : (encList encBits)

private def caiQueryY (inp : CaiRoundInput) (sideZ : List (List Bool)) : CaiOracleQuery :=
  ⟨false, inp.instWord, inp.lenY, inp.lenZ, 0, [], sideZ, []⟩

private def caiQueryZ (inp : CaiRoundInput) (sideY : List (List Bool)) : CaiOracleQuery :=
  ⟨true, inp.instWord, inp.lenY, inp.lenZ, 0, [], sideY, []⟩

private def caiRoundTrialInput (inp : CaiRoundInput) (st : CaiRoundState) : CaiTrialInput :=
  let roundLen := inp.numTrials * inp.seedStride
  let roundCoins := BitString.listBlock roundLen inp.coins st.roundIdx
  let hashDim := inp.lenY - st.roundIdx + 1
  ⟨inp.instWord, inp.lenY, inp.lenZ, hashDim, inp.seedStride, inp.numTrials, st.sideZ, roundCoins⟩

private def caiRoundStepProgram (inp : CaiRoundInput) (st : CaiRoundState) :
    WordQueryComp Unit CaiRoundState := do
  if st.result.isSome then
    pure ⟨st.roundIdx + 1, st.result, st.sideZ⟩
  else
    let hasY ← queryBit (encCaiOracleQuery (caiQueryY inp st.sideZ))
    if !hasY then
      pure ⟨st.roundIdx + 1, some false, st.sideZ⟩
    else
      let trialSt ← buildTrialListProgram (caiRoundTrialInput inp st)
      let qZ := caiQueryZ inp trialSt.found
      let hasZ ← queryBit (encCaiOracleQuery qZ)
      if !hasZ then
        pure ⟨st.roundIdx + 1, some true, st.sideZ⟩
      else
        (fun z => ⟨st.roundIdx + 1, none, st.sideZ ++ [z]⟩) <$> extractBitsProgram qZ

private theorem isOraclePPTOn_caiRoundStepProgram :
    IsOraclePPTOn (encProd encCaiRoundInput encCaiRoundState) encCaiRoundState
      (fun pair : CaiRoundInput × CaiRoundState =>
        OracleComp.interpret ProbOracleComp.query (caiRoundStepProgram pair.1 pair.2)) := by
  have _ : IsOraclePPTOn encBits encBool
      (fun w => OracleComp.interpret ProbOracleComp.query (queryBit w)) :=
    isOraclePPTOn_queryBit .id'
  have _ := isOraclePPTOn_extractBitsProgram.1
  have _ := isOraclePPTOn_buildTrialListProgram.1
  have hprog : IsOraclePPTOn (encProd encCaiRoundInput encCaiRoundState) encCaiRoundState
      (fun pair : CaiRoundInput × CaiRoundState =>
        if pair.2.result.isSome then
          pure ⟨pair.2.roundIdx + 1, pair.2.result, pair.2.sideZ⟩
        else do
          let hasY ← OracleComp.interpret ProbOracleComp.query
            (queryBit (encCaiOracleQuery (caiQueryY pair.1 pair.2.sideZ)))
          if !hasY then
            pure ⟨pair.2.roundIdx + 1, some false, pair.2.sideZ⟩
          else do
            let trialSt ← OracleComp.interpret ProbOracleComp.query
              (buildTrialListProgram (caiRoundTrialInput pair.1 pair.2))
            let hasZ ← OracleComp.interpret ProbOracleComp.query
              (queryBit (encCaiOracleQuery (caiQueryZ pair.1 trialSt.found)))
            if !hasZ then
              pure ⟨pair.2.roundIdx + 1, some true, pair.2.sideZ⟩
            else
              (fun z => CaiRoundState.mk (pair.2.roundIdx + 1) none (pair.2.sideZ ++ [z])) <$>
                OracleComp.interpret ProbOracleComp.query
                  (extractBitsProgram (caiQueryZ pair.1 trialSt.found))) := by
    realize_ppt [caiQueryY, caiQueryZ, caiRoundTrialInput, BitString.listBlock]
  refine hprog.congr fun pair _ _ _ => congrArg (fun prog => ProbOracleComp.runWith _ prog _) ?_
  dsimp only [caiRoundStepProgram]
  split_ifs with h1
  · simp only [OracleComp.interpret_pure]
  · simp only [OracleComp.interpret_bind]
    congr 1
    funext hasY
    split_ifs with h2
    · simp only [OracleComp.interpret_pure]
    · simp only [OracleComp.interpret_bind]
      congr 1
      funext trialSt
      congr 1
      funext hasZ
      split_ifs <;> simp only [OracleComp.interpret_pure, OracleComp.interpret_map]

private theorem isOraclePPTOn_caiRoundLoop :
    IsOraclePPTOn encCaiRoundInput encCaiRoundState
        (fun inp => OracleComp.interpret ProbOracleComp.query
          (OracleComp.iterate (inp.lenY + 1) (caiRoundStepProgram inp) ⟨0, none, []⟩)) ∧
      ∀ inp st, st ∈ OracleComp.support (OracleComp.interpret ProbOracleComp.query
          (OracleComp.iterate (inp.lenY + 1) (caiRoundStepProgram inp) ⟨0, none, []⟩)) →
        st.roundIdx = inp.lenY + 1 ∧ st.sideZ.length ≤ inp.lenY + 1 ∧
          ∀ z ∈ st.sideZ, z.length = inp.lenZ := by
  have hcount : ComputableInPolyTime (fun inp : CaiRoundInput => inp.lenY + 1)
      encCaiRoundInput encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun _ : CaiRoundInput => CaiRoundState.mk 0 none [])
      encCaiRoundInput encCaiRoundState := by fun_prop
  have hsize : PolyBounded (fun inp => (encCaiRoundInput inp).length)
      (fun inp => 2 * (encCaiRoundInput inp).length + 12 +
        ((encCaiRoundInput inp).length + 1) * (2 * (encCaiRoundInput inp).length + 1)) := by
    growth_poly
  have hit := IsOraclePPTOn.iterateWith_spec (input := encCaiRoundInput)
    (stateEncoding := encCaiRoundState)
    (count := fun inp => inp.lenY + 1)
    (initial := fun _ => ⟨0, none, []⟩)
    (step := fun inp st => OracleComp.interpret ProbOracleComp.query (caiRoundStepProgram inp st))
    hcount hinit isOraclePPTOn_caiRoundStepProgram
    (fun inp i st => st.roundIdx = i ∧ st.sideZ.length ≤ i ∧ ∀ z ∈ st.sideZ, z.length = inp.lenZ)
    (fun _ => ⟨rfl, Nat.zero_le _, fun _ hz => nomatch hz⟩)
    (fun inp i st _ ⟨hidx, hlen, hz⟩ next hnext => by
      dsimp only [caiRoundStepProgram] at hnext
      by_cases hres : st.result.isSome
      · supp_cases hnext [ite_eq_left hres, OracleComp.interpret_pure]
        exact ⟨by simp only [hidx], by simp only [hlen.trans (Nat.le_succ i)], hz⟩
      · supp_cases hnext [ite_eq_right hres, OracleComp.interpret_bind] with ⟨hasY, -, hnext₁⟩
        by_cases hY : !hasY
        · supp_cases hnext₁ [ite_eq_left hY, OracleComp.interpret_pure]
          exact ⟨by simp only [hidx], by simp only [hlen.trans (Nat.le_succ i)], hz⟩
        · supp_cases hnext₁ [ite_eq_right hY, OracleComp.interpret_bind] with
            ⟨trialSt, -, hasZ, -, hnext₃⟩
          by_cases hZ : !hasZ
          · supp_cases hnext₃ [ite_eq_left hZ, OracleComp.interpret_pure]
            exact ⟨by simp only [hidx], by simp only [hlen.trans (Nat.le_succ i)], hz⟩
          · supp_cases hnext₃ [ite_eq_right hZ, OracleComp.interpret_map] with ⟨z, hzSup, rfl⟩
            have hzLen := isOraclePPTOn_extractBitsProgram.2
              (caiQueryZ inp trialSt.found) z hzSup
            simp only [caiQueryZ, ↓reduceIte] at hzLen
            refine ⟨by simp only [hidx], ?_, fun w hw => ?_⟩
            · simp only [List.length_append, List.length_singleton]
              omega
            · rcases List.mem_append.mp hw with hw' | hw'
              · exact hz w hw'
              · rw [List.mem_singleton.mp hw']
                exact hzLen)
    hsize
    (fun inp i st hi ⟨hidx, hlen, hz⟩ => by
      have hlenY_le : inp.lenY ≤ (encCaiRoundInput inp).length := by
        simpa only [encUnary_apply, List.length_replicate] using
          encCaiRoundInput_lenY_length_le inp
      have hlenZ_le : inp.lenZ ≤ (encCaiRoundInput inp).length := by
        simpa only [encUnary_apply, List.length_replicate] using
          encCaiRoundInput_lenZ_length_le inp
      have hres_le : (encOption encBool st.result).length ≤ 2 := by
        cases st.result with
        | none =>
          simp only [encOption_none, List.length_nil]
          decide
        | some b =>
          rw [encOption_some, encBool_apply]
          simp only [List.length_cons, List.length_nil]
          decide
      have hside_le : (encList encBits st.sideZ).length ≤
          ((encCaiRoundInput inp).length + 1) * (2 * (encCaiRoundInput inp).length + 1) := by
        have h1 := length_encList_le encBits st.sideZ (b := inp.lenZ) fun z hz' =>
          by simp only [encBits_apply, hz z hz', le_rfl]
        exact h1.trans (Nat.mul_le_mul (hlen.trans (hi.trans (Nat.add_le_add_right hlenY_le 1)))
          (by omega))
      simp only [encCaiRoundState_apply, encCaiRoundStateFields, length_encProd,
        encUnary_apply, List.length_replicate, hidx]
      omega)
  refine ⟨?_, ?_⟩
  · simpa only [OracleComp.interpret_iterate] using hit.1
  · intro inp st hst
    rw [OracleComp.interpret_iterate] at hst
    exact hit.2 inp st hst

/-- Complete Cai `WordQueryComp` oracle algorithm for an `S₂P` verifier `(p, q)`.
Runs `m + 1` rounds via `caiRoundStepProgram` and finishes with **Step 4**: if still
undecided (`finalSt.result = none`), queries `Q_Y(finalSt.sideZ)` one final time and outputs
`some false` when `false` (`none` when `true`). -/
private def caiRoundInputOf (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (x : α × List Bool) : CaiRoundInput :=
  let m := p.eval (enc x.1).length
  let mZ := q.eval (enc x.1).length
  let numTrials := 16 * (m + mZ + 4)
  let seedStride := (m + 1) * m + (m + 1)
  ⟨enc x.1, m, mZ, numTrials, seedStride, x.2⟩

private def caiProgram (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (x : α × List Bool) : WordQueryComp Unit (Option Bool) := do
  let inp := caiRoundInputOf enc p q x
  let finalSt ← OracleComp.iterate (inp.lenY + 1) (caiRoundStepProgram inp) ⟨0, none, []⟩
  if finalSt.result.isSome then
    pure finalSt.result
  else
    (fun hasY => if !hasY then some false else none) <$>
      queryBit (encCaiOracleQuery (caiQueryY inp finalSt.sideZ))

private theorem isOraclePPTOn_caiProgram (enc : α ↪ List Bool) (p q : Polynomial ℕ) :
    IsOraclePPTOn (encProd enc encBits) (encOption encBool)
      (fun x => OracleComp.interpret ProbOracleComp.query (caiProgram enc p q x)) := by
  have _ : IsOraclePPTOn encBits encBool
      (fun w => OracleComp.interpret ProbOracleComp.query (queryBit w)) :=
    isOraclePPTOn_queryBit .id'
  have _ := isOraclePPTOn_caiRoundLoop.1
  have _ : ComputableInPolyTime (caiRoundInputOf enc p q) (encProd enc encBits)
      encCaiRoundInput := by
    realize_ppt [caiRoundInputOf]
  have hprog : IsOraclePPTOn (encProd enc encBits) (encOption encBool)
      (fun x : α × List Bool => do
        let inp := caiRoundInputOf enc p q x
        let finalSt ← OracleComp.interpret ProbOracleComp.query
          (OracleComp.iterate (inp.lenY + 1) (caiRoundStepProgram inp) ⟨0, none, []⟩)
        if finalSt.result.isSome then
          pure finalSt.result
        else
          (fun hasY => if !hasY then some false else none) <$>
            OracleComp.interpret ProbOracleComp.query
              (queryBit (encCaiOracleQuery (caiQueryY inp finalSt.sideZ)))) := by
    realize_ppt [caiQueryY]
  refine hprog.congr fun x _ _ _ => congrArg (fun prog => ProbOracleComp.runWith _ prog _) ?_
  dsimp only [caiProgram]
  rw [OracleComp.interpret_bind]
  congr 1
  funext st
  split_ifs <;> simp only [OracleComp.interpret_pure, OracleComp.interpret_map]

private noncomputable def caiCoinPoly (p q : Polynomial ℕ) : Polynomial ℕ :=
  (p + 1) * ((Polynomial.C 16 * (p + q + Polynomial.C 4)) * ((p + 1) * p + (p + 1)))

private theorem caiCoinPoly_eval (p q : Polynomial ℕ) (n : ℕ) :
    (caiCoinPoly p q).eval n =
      (p.eval n + 1) * ((16 * (p.eval n + q.eval n + 4)) *
        ((p.eval n + 1) * p.eval n + (p.eval n + 1))) := by
  simp only [caiCoinPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C]

/-! #### Zero-error soundness and probabilistic completeness of `caiProgram` -/

private noncomputable def caiStateAt (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (t : ℕ) (coins : List Bool) :
    CaiRoundState :=
  OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
    (OracleComp.iterate t (caiRoundStepProgram (caiRoundInputOf enc p q (a, coins))) ⟨0, none, []⟩)

private theorem caiStateAt_zero (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (coins : List Bool) :
    caiStateAt enc p q V_raw a 0 coins = ⟨0, none, []⟩ := rfl

private theorem caiStateAt_succ (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (t : ℕ) (coins : List Bool) :
    caiStateAt enc p q V_raw a (t + 1) coins =
      OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (caiRoundStepProgram (caiRoundInputOf enc p q (a, coins))
          (caiStateAt enc p q V_raw a t coins)) := by
  unfold caiStateAt
  rw [OracleComp.interpret_id_iterate, Function.iterate_succ_apply',
    ← OracleComp.interpret_id_iterate]

private theorem caiRoundStepProgram_congr_coins {inp₁ inp₂ : CaiRoundInput}
    (h1 : inp₁.instWord = inp₂.instWord) (h2 : inp₁.lenY = inp₂.lenY)
    (h3 : inp₁.lenZ = inp₂.lenZ) (h4 : inp₁.numTrials = inp₂.numTrials)
    (h5 : inp₁.seedStride = inp₂.seedStride) (st : CaiRoundState)
    (hcoins :
      BitString.listBlock (inp₁.numTrials * inp₁.seedStride) inp₁.coins st.roundIdx =
        BitString.listBlock (inp₂.numTrials * inp₂.seedStride) inp₂.coins st.roundIdx) :
    caiRoundStepProgram inp₁ st = caiRoundStepProgram inp₂ st := by
  rcases inp₁ with ⟨iw₁, ly₁, lz₁, nt₁, ss₁, c₁⟩
  rcases inp₂ with ⟨iw₂, ly₂, lz₂, nt₂, ss₂, c₂⟩
  dsimp only at h1 h2 h3 h4 h5 hcoins
  subst h1 h2 h3 h4 h5
  simp only [caiRoundStepProgram, caiQueryY, caiQueryZ, caiRoundTrialInput, hcoins]

private theorem caiStateAt_roundIdx (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (t : ℕ) (coins : List Bool) :
    (caiStateAt enc p q V_raw a t coins).roundIdx = t := by
  induction t with
  | zero => rfl
  | succ k ihk =>
    rw [caiStateAt_succ]
    change (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (caiRoundStepProgram _ _)).run.roundIdx = _
    dsimp only [caiRoundStepProgram]
    split_ifs
    · simp only [OracleComp.interpret_pure, Id.run_pure]
      exact congrArg (· + 1) ihk
    · simp only [OracleComp.interpret_bind, Id.run_bind]
      split_ifs
      · simp only [OracleComp.interpret_pure, Id.run_pure]
        exact congrArg (· + 1) ihk
      · simp only [OracleComp.interpret_bind, Id.run_bind]
        split_ifs
        · simp only [OracleComp.interpret_pure, Id.run_pure]
          exact congrArg (· + 1) ihk
        · simp only [OracleComp.interpret_map, Id.run_map]
          exact congrArg (· + 1) ihk

private theorem caiStateAt_take_eq (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (coins₁ coins₂ : List Bool) (t : ℕ)
    (htake : coins₁.take (t * (16 * (p.eval (enc a).length + q.eval (enc a).length + 4) *
        ((p.eval (enc a).length + 1) * p.eval (enc a).length + (p.eval (enc a).length + 1)))) =
      coins₂.take (t * (16 * (p.eval (enc a).length + q.eval (enc a).length + 4) *
        ((p.eval (enc a).length + 1) * p.eval (enc a).length + (p.eval (enc a).length + 1))))) :
    ∀ j ≤ t, caiStateAt enc p q V_raw a j coins₁ = caiStateAt enc p q V_raw a j coins₂ := by
  intro j hj
  induction j with
  | zero => simp only [caiStateAt_zero]
  | succ j ih =>
    rw [caiStateAt_succ, caiStateAt_succ, ih (Nat.le_of_succ_le hj)]
    have hblock :
        BitString.listBlock
          ((caiRoundInputOf enc p q (a, coins₁)).numTrials *
            (caiRoundInputOf enc p q (a, coins₁)).seedStride)
          coins₁ (caiStateAt enc p q V_raw a j coins₂).roundIdx =
        BitString.listBlock
          ((caiRoundInputOf enc p q (a, coins₂)).numTrials *
            (caiRoundInputOf enc p q (a, coins₂)).seedStride)
          coins₂ (caiStateAt enc p q V_raw a j coins₂).roundIdx := by
      rw [caiStateAt_roundIdx]
      dsimp only [caiRoundInputOf, BitString.listBlock]
      set R := 16 * (p.eval (enc a).length + q.eval (enc a).length + 4) *
        ((p.eval (enc a).length + 1) * p.eval (enc a).length + (p.eval (enc a).length + 1))
      have hmul : (j + 1) * R ≤ t * R := Nat.mul_le_mul_right R hj
      have hle : R ≤ t * R - j * R := by
        rw [Nat.add_mul] at hmul
        omega
      have hsub1 : (coins₁.take (t * R)).drop (j * R) =
          (coins₁.drop (j * R)).take (t * R - j * R) := List.drop_take
      have hsub2 : (coins₂.take (t * R)).drop (j * R) =
          (coins₂.drop (j * R)).take (t * R - j * R) := List.drop_take
      have htake1 : ((coins₁.drop (j * R)).take (t * R - j * R)).take R =
          (coins₁.drop (j * R)).take R := by
        rw [List.take_take, Nat.min_eq_left hle]
      have htake2 : ((coins₂.drop (j * R)).take (t * R - j * R)).take R =
          (coins₂.drop (j * R)).take R := by
        rw [List.take_take, Nat.min_eq_left hle]
      rw [← htake1, ← htake2, ← hsub1, ← hsub2, htake]
    have hstepEq := caiRoundStepProgram_congr_coins (inp₁ := caiRoundInputOf enc p q (a, coins₁))
      (inp₂ := caiRoundInputOf enc p q (a, coins₂)) rfl rfl rfl rfl rfl
      (caiStateAt enc p q V_raw a j coins₂) hblock
    rw [hstepEq]

private theorem caiStateAt_append_left (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (t : ℕ) (u rest : List Bool)
    (hlen : t * (16 * (p.eval (enc a).length + q.eval (enc a).length + 4) *
      ((p.eval (enc a).length + 1) * p.eval (enc a).length + (p.eval (enc a).length + 1))) ≤
      u.length) :
    caiStateAt enc p q V_raw a t (u ++ rest) = caiStateAt enc p q V_raw a t u :=
  caiStateAt_take_eq enc p q V_raw a (u ++ rest) u t (List.take_append_of_le_length hlen) t le_rfl

private theorem length_mem_found_buildTrialListProgram {V_raw : List Bool × List Bool → Bool}
    (inp : CaiTrialInput) :
    ∀ y ∈ (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (buildTrialListProgram inp)).found, y.length = inp.lenY := by
  classical
  have hind : ∀ j : ℕ, ∀ y ∈ (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (OracleComp.iterate j (caiTrialStepProgram inp) ⟨0, []⟩)).found, y.length = inp.lenY := by
    intro j
    induction j with
    | zero =>
      rw [OracleComp.interpret_id_iterate, Function.iterate_zero_apply]
      intro y hy
      exact nomatch hy
    | succ j ih =>
      rw [OracleComp.interpret_id_iterate, Function.iterate_succ_apply',
        ← OracleComp.interpret_id_iterate]
      change ∀ y ∈ (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (caiTrialStepProgram inp _)).run.found, y.length = inp.lenY
      dsimp only [caiTrialStepProgram]
      simp only [OracleComp.interpret_bind, Id.run_bind]
      set st := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (OracleComp.iterate j (caiTrialStepProgram inp) ⟨0, []⟩)
      by_cases hhit : (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
          (queryBit (encCaiOracleQuery (trialSeedQuery inp st.trialIdx)))).run = true
      · simp only [ite_eq_left hhit, OracleComp.interpret_map, Id.run_map]
        have hqMem : { trialSeedQuery inp st.trialIdx with prefixBits := [] } ∈
            encCaiOracleQuery ⁻¹' caiOracle V_raw := by
          dsimp only [Id.run] at hhit
          rw [interpret_queryBit_encCaiOracleQuery, decide_eq_true_eq] at hhit
          rw [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image]
          simpa only [trialSeedQuery] using hhit
        have hyLen := (interpret_extractBitsProgram hqMem).1
        simp only [trialSeedQuery, Bool.false_eq_true, ↓reduceIte] at hyLen
        intro y hy
        rcases List.mem_append.mp hy with hy' | hy'
        · exact ih y hy'
        · rw [List.mem_singleton.mp hy']
          exact hyLen
      · simp only [ite_eq_right hhit, OracleComp.interpret_pure, Id.run_pure]
        exact ih
  exact hind inp.numTrials

/-- On any member `a ∈ A`, the YES survivability query `caiQueryY` holds against any list `sideZ`
of counterexamples of length `q(|enc a|)`. -/
private theorem caiQueryY_holds_of_mem {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    {V_raw : List Bool × List Bool → Bool}
    (hagree : ∀ a w, V_raw (enc a, w) = V (a, w))
    (hS : IsS2PVerifier enc p q V A) {a : α} (ha : a ∈ A) (coins : List Bool)
    {sideZ : List (List Bool)} (hzLen : ∀ z ∈ sideZ, z.length = q.eval (enc a).length) :
    caiQueryY (caiRoundInputOf enc p q (a, coins)) sideZ ∈
      {q' : CaiOracleQuery | caiQueryHolds V_raw q'} := by
  obtain ⟨yStar, hyStarLen, hyStar⟩ := (hS a).1 ha
  simp only [Set.mem_ofPred_eq, caiQueryHolds, caiQueryY, caiRoundInputOf,
    Bool.false_eq_true, ↓reduceIte]
  refine ⟨yStar, hyStarLen, List.nil_prefix, ?_, fun z hz => ?_⟩
  · rw [hashZero_eq_true_iff]
    ext i
    exact Fin.elim0 i
  · rw [hagree]
    exact hyStar z (hzLen z hz)

/-- Structural invariant on `caiStateAt` needed for zero-error soundness (`sideZ` always has words
of length `mZ`, and `result` never disagrees with `a ∈ A`). -/
private theorem caiStateAt_soundness {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    {V_raw : List Bool × List Bool → Bool}
    (hagree : ∀ a w, V_raw (enc a, w) = V (a, w))
    (hS : IsS2PVerifier enc p q V A) (a : α) (coins : List Bool) (t : ℕ) :
    let st := caiStateAt enc p q V_raw a t coins
    st.roundIdx = t ∧
      (∀ z ∈ st.sideZ, z.length = q.eval (enc a).length) ∧
      (st.result = some true → a ∈ A) ∧
      (st.result = some false → a ∉ A) := by
  classical
  let m := p.eval (enc a).length
  induction t with
  | zero =>
    rw [caiStateAt_zero]
    exact ⟨rfl, fun _ hz => (List.not_mem_nil hz).elim,
      fun h => by simp at h, fun h => by simp at h⟩
  | succ t ih =>
    rcases ih with ⟨hidx, hzLen, htrue, hfalse⟩
    rw [caiStateAt_succ]
    change let st := (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (caiRoundStepProgram (caiRoundInputOf enc p q (a, coins))
        (caiStateAt enc p q V_raw a t coins))).run
      st.roundIdx = t + 1 ∧ (∀ z ∈ st.sideZ, z.length = q.eval (enc a).length) ∧
        (st.result = some true → a ∈ A) ∧ (st.result = some false → a ∉ A)
    dsimp only [caiRoundStepProgram]
    by_cases hres : (caiStateAt enc p q V_raw a t coins).result.isSome
    · simp only [ite_eq_left hres, OracleComp.interpret_pure, Id.run_pure]
      exact ⟨congrArg (· + 1) hidx, hzLen, htrue, hfalse⟩
    · simp only [ite_eq_right hres, OracleComp.interpret_bind, Id.run_bind]
      set hasY := (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (queryBit (encCaiOracleQuery (caiQueryY (caiRoundInputOf enc p q (a, coins))
          (caiStateAt enc p q V_raw a t coins).sideZ)))).run
      have hhasY : hasY = decide (caiQueryY (caiRoundInputOf enc p q (a, coins))
          (caiStateAt enc p q V_raw a t coins).sideZ ∈
          {q' : CaiOracleQuery | caiQueryHolds V_raw q'}) := by
        dsimp only [hasY, Id.run]
        rw [interpret_queryBit_encCaiOracleQuery]
      by_cases hY : !hasY
      · simp only [ite_eq_left hY, OracleComp.interpret_pure, Id.run_pure]
        refine ⟨congrArg (· + 1) hidx, hzLen, fun h => by simp at h, fun _ ha => ?_⟩
        rw [hhasY, Bool.not_eq_true', decide_eq_false_iff_not] at hY
        exact hY (caiQueryY_holds_of_mem hagree hS ha coins hzLen)
      · simp only [ite_eq_right hY, OracleComp.interpret_bind, Id.run_bind]
        let trialInp := caiRoundTrialInput (caiRoundInputOf enc p q (a, coins))
          (caiStateAt enc p q V_raw a t coins)
        let trialSt := (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
          (buildTrialListProgram trialInp)).run
        have hTlen : ∀ y ∈ trialSt.found, y.length = m :=
          length_mem_found_buildTrialListProgram trialInp
        set hasZ := (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
          (queryBit (encCaiOracleQuery (caiQueryZ (caiRoundInputOf enc p q (a, coins))
            trialSt.found)))).run
        have hhasZ : hasZ = decide (caiQueryZ (caiRoundInputOf enc p q (a, coins)) trialSt.found ∈
            {q' : CaiOracleQuery | caiQueryHolds V_raw q'}) := by
          dsimp only [hasZ, Id.run]
          rw [interpret_queryBit_encCaiOracleQuery]
        by_cases hZ : !hasZ
        · simp only [ite_eq_left hZ, OracleComp.interpret_pure, Id.run_pure]
          refine ⟨congrArg (· + 1) hidx, hzLen, fun _ => by_contra fun ha => ?_,
            fun h => by simp at h⟩
          obtain ⟨zStar, hzStarLen, hzStar⟩ := (hS a).2 ha
          have hholds : caiQueryZ (caiRoundInputOf enc p q (a, coins)) trialSt.found ∈
              {q' : CaiOracleQuery | caiQueryHolds V_raw q'} := by
            simp only [Set.mem_ofPred_eq, caiQueryHolds, caiQueryZ, caiRoundInputOf, ↓reduceIte]
            refine ⟨zStar, hzStarLen, List.nil_prefix, fun y hy => ?_⟩
            rw [hagree]
            exact hzStar y (hTlen y hy)
          rw [hhasZ, Bool.not_eq_true', decide_eq_false_iff_not] at hZ
          exact hZ hholds
        · simp only [ite_eq_right hZ, OracleComp.interpret_map, Id.run_map]
          have hZmem : caiQueryZ (caiRoundInputOf enc p q (a, coins)) trialSt.found ∈
              {q' : CaiOracleQuery | caiQueryHolds V_raw q'} := by
            rw [hhasZ] at hZ
            simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using hZ
          have hqZmem : { caiQueryZ (caiRoundInputOf enc p q (a, coins)) trialSt.found with
              prefixBits := [] } ∈ encCaiOracleQuery ⁻¹' caiOracle V_raw := by
            rw [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image]
            simpa only [caiQueryZ] using hZmem
          have hextr := interpret_extractBitsProgram hqZmem
          refine ⟨congrArg (· + 1) hidx, fun w hw => ?_, fun h => by simp at h,
            fun h => by simp at h⟩
          rcases List.mem_append.mp hw with hw' | hw'
          · exact hzLen w hw'
          · rw [List.mem_singleton.mp hw']
            simpa only [caiQueryZ, caiRoundInputOf, trialSt, trialInp, Id.run, ↓reduceIte] using
              hextr.1

/-- Surviving YES-witness set `Y(S)` at state `st` for raw verifier `V_raw` and instance `a`. -/
private def survivingY (V_raw : List Bool × List Bool → Bool) (a : α)
    (enc : α ↪ List Bool) (m : ℕ) (sideZ : List (List Bool)) : Finset (BitString m) :=
  univ.filter fun y => sideZ.all fun z => V_raw (enc a, List.ofFn y ++ z)

private def goodAt (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (t : ℕ) (coins : List Bool) : Prop :=
  let st := caiStateAt enc p q V_raw a t coins
  st.result.isSome ∨
    2 ^ t * (survivingY V_raw a enc (p.eval (enc a).length) st.sideZ).card ≤
      2 ^ p.eval (enc a).length

private theorem mem_found_buildTrialListProgram {V_raw : List Bool × List Bool → Bool}
    (inp : CaiTrialInput) (i : ℕ) (hi : i < inp.numTrials) (y₀ : List Bool)
    (hy₀Len : y₀.length = inp.lenY)
    (hy₀Hash : hashZero inp.hashDim inp.lenY
      ((BitString.listBlock inp.seedStride inp.roundCoins i).take
        (inp.hashDim * inp.lenY + inp.hashDim)) y₀ = true)
    (hy₀All : ∀ z ∈ inp.sideList, V_raw (inp.instWord, y₀ ++ z) = true)
    (huniq : ∀ y : List Bool, y.length = inp.lenY →
      hashZero inp.hashDim inp.lenY
        ((BitString.listBlock inp.seedStride inp.roundCoins i).take
          (inp.hashDim * inp.lenY + inp.hashDim)) y = true →
      (∀ z ∈ inp.sideList, V_raw (inp.instWord, y ++ z) = true) → y = y₀) :
    y₀ ∈ (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (buildTrialListProgram inp)).found := by
  classical
  let stateAt (j : ℕ) : CaiTrialState :=
    OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (OracleComp.iterate j (caiTrialStepProgram inp) ⟨0, []⟩)
  have stateAt_succ : ∀ j, stateAt (j + 1) =
      OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (caiTrialStepProgram inp (stateAt j)) := by
    intro j
    dsimp only [stateAt]
    rw [OracleComp.interpret_id_iterate, Function.iterate_succ_apply',
      ← OracleComp.interpret_id_iterate]
  have hstep (s : CaiTrialState) :
      let s' := (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (caiTrialStepProgram inp s)).run
      s'.trialIdx = s.trialIdx + 1 ∧ s.found ⊆ s'.found := by
    dsimp only [caiTrialStepProgram]
    simp only [OracleComp.interpret_bind, Id.run_bind]
    split_ifs <;> simp only [OracleComp.interpret_map, OracleComp.interpret_pure,
      Id.run_map, Id.run_pure, List.subset_append_left, List.Subset.refl, and_self]
  have hstepMono : ∀ j, (stateAt j).trialIdx = j ∧
      (stateAt j).found ⊆ (stateAt (j + 1)).found := by
    intro j
    refine ⟨?_, ?_⟩
    · induction j with
      | zero =>
        dsimp only [stateAt]
        rw [OracleComp.interpret_id_iterate, Function.iterate_zero_apply]
      | succ j ih =>
        rw [stateAt_succ j]
        exact (hstep (stateAt j)).1.trans (congrArg (· + 1) ih)
    · rw [stateAt_succ j]
      exact (hstep (stateAt j)).2
  have hmemAt : y₀ ∈ (stateAt (i + 1)).found := by
    have hidx : (stateAt i).trialIdx = i := (hstepMono i).1
    rw [stateAt_succ i]
    change y₀ ∈ (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (caiTrialStepProgram inp (stateAt i))).run.found
    dsimp only [caiTrialStepProgram]
    simp only [hidx, OracleComp.interpret_bind, Id.run_bind]
    have hqMem : { trialSeedQuery inp i with prefixBits := [] } ∈
        encCaiOracleQuery ⁻¹' caiOracle V_raw := by
      rw [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image]
      simp only [Set.mem_ofPred_eq, caiQueryHolds, trialSeedQuery, Bool.false_eq_true, ↓reduceIte]
      exact ⟨y₀, hy₀Len, List.nil_prefix, hy₀Hash, hy₀All⟩
    have hqBit : (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (queryBit (encCaiOracleQuery (trialSeedQuery inp i)))).run = true := by
      dsimp only [Id.run]
      rw [interpret_queryBit_encCaiOracleQuery, decide_eq_true_eq]
      rw [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image] at hqMem
      simpa only [trialSeedQuery] using hqMem
    rw [hqBit]
    simp only [↓reduceIte, OracleComp.interpret_map, Id.run_map]
    have hextr := interpret_extractBitsProgram hqMem
    have hyLen : (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (extractBitsProgram (trialSeedQuery inp i))).length = inp.lenY := by
      simpa only [trialSeedQuery, Bool.false_eq_true, ↓reduceIte] using hextr.1
    have hyMem := hextr.2
    simp only [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image,
      Set.mem_ofPred_eq, caiQueryHolds, trialSeedQuery, Bool.false_eq_true, ↓reduceIte] at hyMem
    obtain ⟨w, hwLen, hwPref, hwHash, hwAll⟩ := hyMem
    have hweq : w = OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (extractBitsProgram (trialSeedQuery inp i)) := by
      obtain ⟨t, ht⟩ := hwPref
      have htnil : t = [] := by
        have hlen := congrArg List.length ht
        rw [List.length_append, hwLen] at hlen
        have hyLen' : (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
            (extractBitsProgram (trialSeedQuery inp i))).length = inp.lenY := hyLen
        simp only [caiOracle, caiQueryHolds, trialSeedQuery] at hyLen'
        rw [hyLen'] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      rw [htnil, List.append_nil] at ht
      exact ht.symm
    have hyEq : OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (extractBitsProgram (trialSeedQuery inp i)) = y₀ := by
      rw [← hweq]
      exact huniq w hwLen hwHash hwAll
    simp only [hyEq, Id.run, List.mem_append, List.mem_singleton, or_true]
  have hlift : ∀ d, y₀ ∈ (stateAt (i + 1 + d)).found := by
    intro d
    induction d with
    | zero => simpa only [Nat.add_zero] using hmemAt
    | succ d ih => exact (hstepMono (i + 1 + d)).2 ih
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
  change y₀ ∈ (stateAt inp.numTrials).found
  rw [hd]
  exact hlift d

private def blockBadForZ {α : Type} (enc : α ↪ List Bool)
    (V_raw : List Bool × List Bool → Bool) (a : α) (m mZ k stride d : ℕ)
    (Y : Finset (BitString m)) (z : BitString mZ) (w : BitString (k * stride)) : Prop :=
  ∀ i : Fin k, ¬ ∃ y₀ ∈ Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true,
    Y.filter (fun y => hashZero (d + 1) m
      ((List.ofFn (BitString.block w i)).take ((d + 1) * m + (d + 1)))
      (List.ofFn y) = true) = {y₀}

open Classical in
/-- Unfolding a non-halting round step of `caiRoundStepProgram`: if neither `st` nor the next
state has a definitive result, then the step extracts a counterexample `zList` of length `inp.lenZ`
that kills every candidate in the round's trial list and appends it to `st.sideZ`. -/
private theorem caiRoundStep_not_halted_spec {V_raw : List Bool × List Bool → Bool}
    (inp : CaiRoundInput) (st : CaiRoundState)
    (hst : st.result.isSome = false)
    (hnext : (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (caiRoundStepProgram inp st)).result.isSome = false) :
    let trialSt := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (buildTrialListProgram (caiRoundTrialInput inp st))
    let zList : List Bool := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (extractBitsProgram (caiQueryZ inp trialSt.found))
    (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (caiRoundStepProgram inp st)).sideZ = st.sideZ ++ [zList] ∧
      zList.length = inp.lenZ ∧
      ∀ y ∈ trialSt.found, V_raw (inp.instWord, y ++ zList) = false := by
  intro trialSt zList
  have hnotRes : ¬ st.result.isSome = true := by
    rw [hst]
    exact Bool.false_ne_true
  change ((OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (caiRoundStepProgram inp st)).run).result.isSome = false at hnext
  change ((OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (caiRoundStepProgram inp st)).run).sideZ = _ ∧ _
  dsimp only [caiRoundStepProgram] at hnext ⊢
  simp only [ite_eq_right hnotRes, OracleComp.interpret_bind, Id.run_bind] at hnext ⊢
  set hasY : Bool := (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
    (queryBit (encCaiOracleQuery (caiQueryY inp st.sideZ)))).run
  have hhasY : hasY = true := by
    by_contra hYf
    have hYf' : (!hasY) = true := by
      rw [Bool.eq_false_iff.mpr hYf]
      rfl
    simp only [ite_eq_left hYf', OracleComp.interpret_pure, Id.run_pure] at hnext
    exact Bool.noConfusion hnext
  have hYfFalse : ¬ (!hasY) = true := by
    rw [hhasY]
    exact Bool.false_ne_true
  simp only [ite_eq_right hYfFalse, OracleComp.interpret_bind, Id.run_bind] at hnext ⊢
  set hasZ : Bool := (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
    (queryBit (encCaiOracleQuery (caiQueryZ inp (Id.run trialSt).found)))).run
  have hhasZ : hasZ = true := by
    by_contra hZf
    have hZf' : (!hasZ) = true := by
      rw [Bool.eq_false_iff.mpr hZf]
      rfl
    simp only [ite_eq_left hZf', OracleComp.interpret_pure, Id.run_pure] at hnext
    exact Bool.noConfusion hnext
  have hZfFalse : ¬ (!hasZ) = true := by
    rw [hhasZ]
    exact Bool.false_ne_true
  simp only [ite_eq_right hZfFalse, OracleComp.interpret_map, Id.run_map]
  have hqZmem : { caiQueryZ inp trialSt.found with prefixBits := [] } ∈
      encCaiOracleQuery ⁻¹' caiOracle V_raw := by
    dsimp only [hasZ, Id.run] at hhasZ
    rw [interpret_queryBit_encCaiOracleQuery, decide_eq_true_eq] at hhasZ
    rw [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image]
    simpa only [caiQueryZ] using hhasZ
  have hextr := interpret_extractBitsProgram hqZmem
  have hzLen : zList.length = inp.lenZ := by
    simpa only [zList, caiQueryZ, ↓reduceIte] using hextr.1
  have hzMem := hextr.2
  simp only [Set.mem_preimage, caiOracle, encCaiOracleQuery.injective.mem_set_image,
    Set.mem_ofPred_eq, caiQueryHolds, caiQueryZ, ↓reduceIte] at hzMem
  obtain ⟨zFull, hzFullLen, ⟨tail, ht⟩, hzFullAll⟩ := hzMem
  have hnil : tail = [] := by
    have hl := congrArg List.length ht
    have hzLen' : zList.length = inp.lenZ := hzLen
    simp only [zList, caiOracle, caiQueryHolds, caiQueryZ] at hzLen'
    rw [List.length_append, hzLen', hzFullLen] at hl
    exact List.eq_nil_of_length_eq_zero (by omega)
  rw [hnil, List.append_nil] at ht
  refine ⟨rfl, hzLen, fun y hy => ?_⟩
  have hzEq : zFull = zList := ht.symm
  simpa only [hzEq] using hzFullAll y hy

open Classical in
/-- If a surviving witness `y₀` is uniquely isolated in `Y` by trial `i` of round coin block `w`,
then `List.ofFn y₀` is collected into the round's trial list `buildTrialListProgram`. -/
private theorem mem_trialFound_of_isolated {enc : α ↪ List Bool}
    {V_raw : List Bool × List Bool → Bool} {a : α} {m k stride d : ℕ}
    {sideZ : List (List Bool)} {trialInp : CaiTrialInput}
    (hinst : trialInp.instWord = enc a) (hlenY : trialInp.lenY = m)
    (hdim : trialInp.hashDim = d + 1) (hstride : trialInp.seedStride = stride)
    (htrials : trialInp.numTrials = k) (hside : trialInp.sideList = sideZ)
    (w : BitString (k * stride)) (hcoins : trialInp.roundCoins = List.ofFn w)
    (i : Fin k) {y₀ : BitString m}
    (hy₀Mem : y₀ ∈ survivingY V_raw a enc m sideZ)
    (hiso : (survivingY V_raw a enc m sideZ).filter (fun y =>
      hashZero (d + 1) m ((List.ofFn (BitString.block w i)).take ((d + 1) * m + (d + 1)))
        (List.ofFn y) = true) = {y₀}) :
    List.ofFn y₀ ∈ (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (buildTrialListProgram trialInp)).found := by
  have hslice : (BitString.listBlock trialInp.seedStride trialInp.roundCoins i.val).take
      (trialInp.hashDim * trialInp.lenY + trialInp.hashDim) =
      (List.ofFn (BitString.block w i)).take ((d + 1) * m + (d + 1)) := by
    rw [hstride, hcoins, hdim, hlenY, BitString.listBlock_ofFn]
  refine mem_found_buildTrialListProgram trialInp i.val (htrials ▸ i.isLt)
    (List.ofFn y₀) (by rw [List.length_ofFn, hlenY]) ?_ ?_ ?_
  · rw [hslice, hdim, hlenY]
    have hy₀In : y₀ ∈ (survivingY V_raw a enc m sideZ).filter fun y =>
        hashZero (d + 1) m ((List.ofFn (BitString.block w i)).take ((d + 1) * m + (d + 1)))
          (List.ofFn y) = true := by
      rw [hiso]
      exact mem_singleton_self y₀
    exact (mem_filter.mp hy₀In).2
  · intro z hz
    rw [hside] at hz
    rw [hinst]
    have hYall := (mem_filter.mp hy₀Mem).2
    simp only [List.all_eq_true] at hYall
    exact hYall z hz
  · intro y hyLen hyHash hyAll
    let yVec : BitString m := BitString.ofList m y
    have hyVec : List.ofFn yVec = y := BitString.ofFn_ofList (hlenY ▸ hyLen)
    have hyY : yVec ∈ survivingY V_raw a enc m sideZ := by
      simp only [survivingY, mem_filter, mem_univ, true_and, List.all_eq_true, hyVec]
      intro z hz
      exact hinst ▸ hyAll z (hside ▸ hz)
    have hyFilter : yVec ∈ (survivingY V_raw a enc m sideZ).filter fun y' =>
        hashZero (d + 1) m ((List.ofFn (BitString.block w i)).take ((d + 1) * m + (d + 1)))
          (List.ofFn y') = true := by
      refine mem_filter.mpr ⟨hyY, ?_⟩
      rw [hyVec, ← hslice, ← hdim, ← hlenY]
      exact hyHash
    rw [hiso, mem_singleton] at hyFilter
    rw [← hyVec, hyFilter]

open Classical in
private theorem round_step_fail_implies {enc : α ↪ List Bool} {p q : Polynomial ℕ}
    {V_raw : List Bool × List Bool → Bool} (a : α) {t m mZ k stride d : ℕ}
    (hm : m = p.eval (enc a).length) (hmZ : mZ = q.eval (enc a).length)
    (hk : k = 16 * (m + mZ + 4)) (hstride : stride = (m + 1) * m + (m + 1)) (hd : d = m - t)
    (u : BitString (t * (k * stride))) (w : BitString (k * stride))
    (v : BitString (d * (k * stride)))
    (Y : Finset (BitString m))
    (hY : Y = survivingY V_raw a enc m (caiStateAt enc p q V_raw a t (List.ofFn u)).sideZ)
    (hgood : goodAt enc p q V_raw a t (List.ofFn u))
    (hfail : ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ (List.ofFn w ++ List.ofFn v))) :
    2 ^ t * Y.card ≤ 2 ^ m ∧
      ∃ z : BitString mZ,
        2 ^ m < 2 ^ (t + 1) *
          (Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true).card ∧
        blockBadForZ enc V_raw a m mZ k stride d Y z w := by
  subst hY
  set coins := List.ofFn u ++ (List.ofFn w ++ List.ofFn v)
  have hlenU : t * (16 * (p.eval (enc a).length + q.eval (enc a).length + 4) *
      ((p.eval (enc a).length + 1) * p.eval (enc a).length + (p.eval (enc a).length + 1))) =
      (List.ofFn u).length := by
    simp only [List.length_ofFn, ← hm, ← hmZ, ← hk, ← hstride]
  have hstU : caiStateAt enc p q V_raw a t coins = caiStateAt enc p q V_raw a t (List.ofFn u) :=
    caiStateAt_append_left enc p q V_raw a t (List.ofFn u) (List.ofFn w ++ List.ofFn v) hlenU.le
  set st := caiStateAt enc p q V_raw a t (List.ofFn u)
  set inp := caiRoundInputOf enc p q (a, coins)
  have hidxU : st.roundIdx = t := caiStateAt_roundIdx enc p q V_raw a t (List.ofFn u)
  have hstepEq : caiStateAt enc p q V_raw a (t + 1) coins =
      OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
        (caiRoundStepProgram inp st) := by
    rw [caiStateAt_succ, hstU]
  have hnotIsSome : st.result.isSome = false := by
    by_contra hne
    have htr : st.result.isSome = true := Bool.eq_true_of_not_eq_false hne
    refine hfail (Or.inl ?_)
    rw [hstepEq, caiRoundStepProgram, ite_eq_left htr, OracleComp.interpret_pure]
    exact htr
  have hYbound : 2 ^ t * (survivingY V_raw a enc m st.sideZ).card ≤ 2 ^ m :=
    hm ▸ hgood.resolve_left (fun h => Bool.noConfusion (hnotIsSome.symm.trans h))
  have hnotResNext : (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (caiRoundStepProgram inp st)).result.isSome = false :=
    Bool.eq_false_iff.mpr fun htr => hfail (Or.inl (hstepEq ▸ htr))
  obtain ⟨hsideNext, hzLen, hzKillsT⟩ := caiRoundStep_not_halted_spec inp st hnotIsSome hnotResNext
  set trialSt := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
    (buildTrialListProgram (caiRoundTrialInput inp st))
  set zList : List Bool := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
    (extractBitsProgram (caiQueryZ inp trialSt.found))
  let zVec : BitString mZ := BitString.ofList mZ zList
  have hzVec : List.ofFn zVec = zList := BitString.ofFn_ofList (hzLen.trans hmZ.symm)
  refine ⟨hYbound, zVec, ?_, ?_⟩
  · have hsurv : survivingY V_raw a enc m (st.sideZ ++ [zList]) =
        (survivingY V_raw a enc m st.sideZ).filter fun y =>
          V_raw (enc a, List.ofFn y ++ List.ofFn zVec) = true := by
      ext y
      simp only [survivingY, mem_filter, mem_univ, true_and, List.all_append, List.all_cons,
        List.all_nil, Bool.and_true, Bool.and_eq_true, hzVec]
    have hnotLe : ¬ 2 ^ (t + 1) * (survivingY V_raw a enc m (st.sideZ ++ [zList])).card ≤ 2 ^ m :=
      fun hle => hfail (Or.inr (hstepEq ▸ hsideNext ▸ hm ▸ hle))
    rw [hsurv] at hnotLe
    exact Nat.lt_of_not_le hnotLe
  · intro i ⟨y₀, hy₀G, hiso⟩
    have hcoins_block : (caiRoundTrialInput inp st).roundCoins = List.ofFn w := by
      dsimp only [caiRoundTrialInput, inp, caiRoundInputOf, BitString.listBlock, coins]
      rw [hidxU, ← hm, ← hmZ, ← hk, ← hstride,
        List.drop_left' List.length_ofFn, List.take_left' List.length_ofFn]
    have hfound := mem_trialFound_of_isolated (a := a) (enc := enc) (V_raw := V_raw)
      rfl hm.symm
      (by simp only [caiRoundTrialInput, inp, caiRoundInputOf, hidxU, ← hm, hd])
      (by simp only [caiRoundTrialInput, inp, caiRoundInputOf, ← hm, ← hstride])
      (by simp only [caiRoundTrialInput, inp, caiRoundInputOf, ← hm, ← hmZ, ← hk])
      rfl w hcoins_block i (mem_filter.mp hy₀G).1 hiso
    have hkill := hzKillsT (List.ofFn y₀) hfound
    dsimp only [inp, caiRoundInputOf] at hkill
    rw [← hzVec, (mem_filter.mp hy₀G).2] at hkill
    exact Bool.noConfusion hkill

open Classical in
/-- For fixed surviving set `Y` of size `≤ 2 ^ (m - t)` and heavy counterexample `z`, at most
`(15 / 16) ^ k` of round coin blocks fail to isolate some `y₀ ∈ Y` agreeing with `z` across all `k`
independent trials. -/
private theorem card_filter_blockBadForZ_le {enc : α ↪ List Bool}
    {V_raw : List Bool × List Bool → Bool} (a : α) {t m mZ k stride d : ℕ}
    (htd : t + d = m) (hstride : stride = (m + 1) * m + (m + 1))
    {Y : Finset (BitString m)} (hYcard : 2 ^ t * Y.card ≤ 2 ^ m)
    {z : BitString mZ}
    (hz' : 2 ^ m < 2 ^ (t + 1) *
      (Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true).card) :
    16 ^ k * #{w : BitString (k * stride) | blockBadForZ enc V_raw a m mZ k stride d Y z w} ≤
      15 ^ k * 2 ^ (k * stride) := by
  let badTrial (s : BitString stride) : Prop :=
    ¬ ∃ y₀ ∈ Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true,
      Y.filter (fun y => hashZero (d + 1) m
        ((List.ofFn s).take ((d + 1) * m + (d + 1))) (List.ofFn y) = true) = {y₀}
  have hlenTake : (d + 1) * m + (d + 1) ≤ stride := by
    have hd1 : d + 1 ≤ m + 1 := by omega
    rw [hstride]
    nlinarith
  have hiso :
      16 * #{s : BitString ((d + 1) * m + (d + 1)) |
          ¬ ∃ y₀ ∈ Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true,
            Y.filter (fun y => hashZero (d + 1) m (List.ofFn s) (List.ofFn y) = true) =
              {y₀}} ≤ 15 * 2 ^ ((d + 1) * m + (d + 1)) := by
    convert card_filter_seed_not_isolates_le htd (Finset.filter_subset _ _) hYcard hz'
  have htake := BitString.card_filter_take hlenTake (fun s =>
    ¬ ∃ y₀ ∈ Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true,
      Y.filter (fun y => hashZero (d + 1) m s (List.ofFn y) = true) = {y₀})
  have hbadS : 16 * #{s : BitString stride | badTrial s} ≤ 15 * 2 ^ stride := by
    have htake' : #{s : BitString stride | badTrial s} =
        2 ^ (stride - ((d + 1) * m + (d + 1))) *
          #{s : BitString ((d + 1) * m + (d + 1)) |
            ¬ ∃ y₀ ∈ Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true,
              Y.filter (fun y => hashZero (d + 1) m (List.ofFn s) (List.ofFn y) = true) =
                {y₀}} := by
      convert htake
    calc 16 * #{s : BitString stride | badTrial s}
        = 2 ^ (stride - ((d + 1) * m + (d + 1))) *
            (16 * #{s : BitString ((d + 1) * m + (d + 1)) |
              ¬ ∃ y₀ ∈ Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true,
                Y.filter (fun y => hashZero (d + 1) m (List.ofFn s) (List.ofFn y) = true) =
                  {y₀}}) := by
                    rw [htake']
                    ring
      _ ≤ 2 ^ (stride - ((d + 1) * m + (d + 1))) * (15 * 2 ^ ((d + 1) * m + (d + 1))) :=
          Nat.mul_le_mul_left _ hiso
      _ = 15 * (2 ^ (stride - ((d + 1) * m + (d + 1))) * 2 ^ ((d + 1) * m + (d + 1))) := by ring
      _ = 15 * 2 ^ stride := by rw [← pow_add, Nat.sub_add_cancel hlenTake]
  have hblock : #{w : BitString (k * stride) | blockBadForZ enc V_raw a m mZ k stride d Y z w} =
      #{s : BitString stride | badTrial s} ^ k := by
    rw [← BitString.card_filter_forall_block k stride badTrial]
    exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)
  rw [hblock, ← mul_pow]
  exact (Nat.pow_le_pow_left hbadS k).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm stride k])

open Classical in
/-- Fixed-prefix single-round failure bound: conditioning on the coins `u` of the first `t` rounds,
at most `2 ^ mZ * (15 / 16) ^ k` of the remaining suffixes fail in round `t + 1`. -/
private theorem card_filter_round_fail_of_prefix_le {enc : α ↪ List Bool} {p q : Polynomial ℕ}
    {V_raw : List Bool × List Bool → Bool} (a : α) {t m mZ k stride d : ℕ}
    (hm : m = p.eval (enc a).length) (hmZ : mZ = q.eval (enc a).length)
    (hk : k = 16 * (m + mZ + 4)) (hstride : stride = (m + 1) * m + (m + 1))
    (hd : d = m - t) (htd : t + d = m) (u : BitString (t * (k * stride))) :
    16 ^ k * #{wv : BitString (k * stride + d * (k * stride)) |
        goodAt enc p q V_raw a t (List.ofFn u ++ List.ofFn wv) ∧
          ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ List.ofFn wv)} ≤
      2 ^ mZ * 15 ^ k * 2 ^ (k * stride + d * (k * stride)) := by
  have hlenU : t * (16 * (p.eval (enc a).length + q.eval (enc a).length + 4) *
      ((p.eval (enc a).length + 1) * p.eval (enc a).length +
        (p.eval (enc a).length + 1))) = (List.ofFn u).length := by
    simp only [List.length_ofFn, ← hm, ← hmZ, ← hk, ← hstride]
  have hgoodU_eq (wv : BitString (k * stride + d * (k * stride))) :
      goodAt enc p q V_raw a t (List.ofFn u ++ List.ofFn wv) ↔
        goodAt enc p q V_raw a t (List.ofFn u) := by
    have hst := caiStateAt_append_left enc p q V_raw a t (List.ofFn u) (List.ofFn wv) hlenU.le
    simp only [goodAt, hst]
  by_cases hgu : goodAt enc p q V_raw a t (List.ofFn u)
  · have hgu' : (caiStateAt enc p q V_raw a t (List.ofFn u)).result.isSome = true ∨
        2 ^ t * (survivingY V_raw a enc m
          (caiStateAt enc p q V_raw a t (List.ofFn u)).sideZ).card ≤ 2 ^ m := by
      dsimp only [goodAt] at hgu
      rwa [← hm] at hgu
    rcases hgu' with hres | hYcard
    · have hzero : ∀ wv : BitString (k * stride + d * (k * stride)),
          ¬ (goodAt enc p q V_raw a t (List.ofFn u ++ List.ofFn wv) ∧
            ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ List.ofFn wv)) := fun wv ⟨_, hnwv⟩ =>
        hnwv (Or.inl (by
          have hst := caiStateAt_append_left enc p q V_raw a t (List.ofFn u) (List.ofFn wv)
            hlenU.le
          rw [caiStateAt_succ, hst]
          dsimp only [caiRoundStepProgram]
          rw [ite_eq_left hres, OracleComp.interpret_pure]
          exact hres))
      rw [Finset.filter_eq_empty_iff.mpr fun wv _ => hzero wv, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
    · set Y := survivingY V_raw a enc m (caiStateAt enc p q V_raw a t (List.ofFn u)).sideZ
      let badZ := (univ : Finset (BitString mZ)).filter fun z =>
        2 ^ m < 2 ^ (t + 1) *
          (Y.filter fun y => V_raw (enc a, List.ofFn y ++ List.ofFn z) = true).card
      let badW : Finset (BitString (k * stride)) := univ.filter fun w =>
        ∃ z ∈ badZ, blockBadForZ enc V_raw a m mZ k stride d Y z w
      have hsplit2_eq :
          #{wv : BitString (k * stride + d * (k * stride)) |
              goodAt enc p q V_raw a t (List.ofFn u ++ List.ofFn wv) ∧
                ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ List.ofFn wv)} =
            ∑ w : BitString (k * stride), #{v : BitString (d * (k * stride)) |
              goodAt enc p q V_raw a t (List.ofFn u ++ (List.ofFn w ++ List.ofFn v)) ∧
                ¬ goodAt enc p q V_raw a (t + 1)
                    (List.ofFn u ++ (List.ofFn w ++ List.ofFn v))} := by
        rw [← BitString.card_filter_ofFn_add (k * stride) (d * (k * stride))
          (fun w_l v_l => goodAt enc p q V_raw a t (List.ofFn u ++ (w_l ++ v_l)) ∧
            ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ (w_l ++ v_l)))]
        refine congrArg Finset.card (Finset.filter_congr fun wv _ => ?_)
        simp only [List.take_append_drop]
      have hsumV :
          #{wv : BitString (k * stride + d * (k * stride)) |
              goodAt enc p q V_raw a t (List.ofFn u ++ List.ofFn wv) ∧
                ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ List.ofFn wv)} ≤
            badW.card * 2 ^ (d * (k * stride)) := by
        rw [hsplit2_eq]
        calc _ ≤ ∑ w : BitString (k * stride), if w ∈ badW then 2 ^ (d * (k * stride)) else 0 := by
              refine Finset.sum_le_sum fun w _ => ?_
              split_ifs with hw
              · exact (Finset.card_le_univ _).trans_eq BitString.card
              · refine Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
                  fun v _ ⟨_, hnf⟩ => ?_))
                obtain ⟨z, hz1, hz2⟩ := (round_step_fail_implies a hm hmZ hk hstride hd u w v Y rfl
                  hgu hnf).2
                exact hw (mem_filter.mpr ⟨mem_univ _, z, mem_filter.mpr ⟨mem_univ _, hz1⟩, hz2⟩)
          _ = badW.card * 2 ^ (d * (k * stride)) := by
              simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
      have hbadW_bound : 16 ^ k * badW.card ≤ 2 ^ mZ * 15 ^ k * 2 ^ (k * stride) := by
        let perZ (z : BitString mZ) : Finset (BitString (k * stride)) :=
          univ.filter fun w => blockBadForZ enc V_raw a m mZ k stride d Y z w
        have hcovZ : badW ⊆ badZ.biUnion perZ := fun w hw => by
          obtain ⟨z, hz, hbw⟩ := (mem_filter.mp hw).2
          exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨mem_univ _, hbw⟩⟩
        calc 16 ^ k * badW.card
            ≤ 16 ^ k * ∑ z ∈ badZ, (perZ z).card :=
              Nat.mul_le_mul_left _ ((Finset.card_le_card hcovZ).trans Finset.card_biUnion_le)
          _ = ∑ z ∈ badZ, 16 ^ k * (perZ z).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _z ∈ badZ, 15 ^ k * 2 ^ (k * stride) :=
              Finset.sum_le_sum fun z hz =>
                card_filter_blockBadForZ_le a htd hstride hYcard (mem_filter.mp hz).2
          _ = badZ.card * (15 ^ k * 2 ^ (k * stride)) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 ^ mZ * (15 ^ k * 2 ^ (k * stride)) :=
              Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq BitString.card)
          _ = 2 ^ mZ * 15 ^ k * 2 ^ (k * stride) := by ring
      calc 16 ^ k * _ ≤ 16 ^ k * (badW.card * 2 ^ (d * (k * stride))) := Nat.mul_le_mul_left _ hsumV
        _ = (16 ^ k * badW.card) * 2 ^ (d * (k * stride)) := by ring
        _ ≤ (2 ^ mZ * 15 ^ k * 2 ^ (k * stride)) * 2 ^ (d * (k * stride)) :=
            Nat.mul_le_mul_right _ hbadW_bound
        _ = 2 ^ mZ * 15 ^ k * 2 ^ (k * stride + d * (k * stride)) := by
            rw [pow_add, mul_assoc]
  · rw [Finset.filter_eq_empty_iff.mpr fun wv _ ⟨hgw, _⟩ => hgu ((hgoodU_eq wv).mp hgw),
      Finset.card_empty, mul_zero]
    exact Nat.zero_le _

private theorem card_filter_ofFn_congr {n m : ℕ} (h : n = m) (P : List Bool → Prop)
    [DecidablePred fun r : BitString n => P (List.ofFn r)]
    [DecidablePred fun r : BitString m => P (List.ofFn r)] :
    #{r : BitString n | P (List.ofFn r)} = #{r : BitString m | P (List.ofFn r)} := by
  let eCast := finCongr h
  refine Finset.card_equiv (Equiv.piCongrLeft' (fun _ => Bool) eCast) fun r => ?_
  have hlist : List.ofFn (Equiv.piCongrLeft' (fun _ => Bool) eCast r) = List.ofFn r := by
    refine List.ext_getElem (by simp only [List.length_ofFn, h]) fun i hi₁ hi₂ => ?_
    simp only [List.getElem_ofFn, Equiv.piCongrLeft'_apply, eCast]
    rfl
  simp only [mem_filter, mem_univ, true_and, hlist]

open Classical in
/-- Single-round failure bound across all total coin strings `r`: in any round `t ≤ m`, at most a
`2 ^ mZ * (15 / 16) ^ k` fraction of coin strings transition from `goodAt t` to `¬ goodAt (t + 1)`.
-/
private theorem card_filter_round_fail_le {enc : α ↪ List Bool} {p q : Polynomial ℕ}
    {V_raw : List Bool × List Bool → Bool} (a : α) {t m mZ k stride : ℕ}
    (hm : m = p.eval (enc a).length) (hmZ : mZ = q.eval (enc a).length)
    (hk : k = 16 * (m + mZ + 4)) (hstride : stride = (m + 1) * m + (m + 1)) (htm : t ≤ m) :
    16 ^ k * #{r : BitString ((m + 1) * (k * stride)) |
        goodAt enc p q V_raw a t (List.ofFn r) ∧ ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r)} ≤
      2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * (k * stride)) := by
  let d := m - t
  have htd : t + d = m := Nat.add_sub_of_le htm
  have hsplitLen : (m + 1) * (k * stride) =
      t * (k * stride) + (k * stride + d * (k * stride)) := by
    rw [show m + 1 = t + (1 + d) from by omega, add_mul, one_add_mul]
  have hcast :
      #{r : BitString ((m + 1) * (k * stride)) |
          goodAt enc p q V_raw a t (List.ofFn r) ∧
            ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r)} =
        #{r : BitString (t * (k * stride) + (k * stride + d * (k * stride))) |
          goodAt enc p q V_raw a t (List.ofFn r) ∧
            ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r)} := by
    convert card_filter_ofFn_congr hsplitLen fun cs =>
      goodAt enc p q V_raw a t cs ∧ ¬ goodAt enc p q V_raw a (t + 1) cs
  have hfilter_eq :
      #{r : BitString (t * (k * stride) + (k * stride + d * (k * stride))) |
          goodAt enc p q V_raw a t (List.ofFn r) ∧
            ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r)} =
        ∑ u : BitString (t * (k * stride)),
          #{wv : BitString (k * stride + d * (k * stride)) |
            goodAt enc p q V_raw a t (List.ofFn u ++ List.ofFn wv) ∧
              ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ List.ofFn wv)} := by
    rw [← BitString.card_filter_ofFn_add (t * (k * stride)) (k * stride + d * (k * stride))
      (fun u wv => goodAt enc p q V_raw a t (u ++ wv) ∧ ¬ goodAt enc p q V_raw a (t + 1) (u ++ wv))]
    refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
    simp only [List.take_append_drop]
  rw [hcast, hfilter_eq, Finset.mul_sum]
  calc ∑ u : BitString (t * (k * stride)),
        16 ^ k * #{wv : BitString (k * stride + d * (k * stride)) |
          goodAt enc p q V_raw a t (List.ofFn u ++ List.ofFn wv) ∧
            ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn u ++ List.ofFn wv)}
      ≤ ∑ _u : BitString (t * (k * stride)),
          2 ^ mZ * 15 ^ k * 2 ^ (k * stride + d * (k * stride)) :=
        Finset.sum_le_sum fun u _ =>
          card_filter_round_fail_of_prefix_le a hm hmZ hk hstride rfl htd u
    _ = 2 ^ (t * (k * stride)) * (2 ^ mZ * 15 ^ k * 2 ^ (k * stride + d * (k * stride))) := by
        rw [Finset.sum_const, smul_eq_mul, card_univ, BitString.card]
    _ = 2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * (k * stride)) := by
        rw [hsplitLen, pow_add]
        ring

open Classical in
private theorem card_filter_not_goodAt_le_aux {enc : α ↪ List Bool} {p q : Polynomial ℕ}
    {V_raw : List Bool × List Bool → Bool} (a : α) {m mZ k stride : ℕ}
    (hm : m = p.eval (enc a).length) (hmZ : mZ = q.eval (enc a).length)
    (hk : k = 16 * (m + mZ + 4)) (hstride : stride = (m + 1) * m + (m + 1)) :
    16 * #{r : BitString ((m + 1) * (k * stride)) |
      ¬ goodAt enc p q V_raw a (m + 1) (List.ofFn r)} ≤
      2 ^ ((m + 1) * (k * stride)) := by
  have hgood0 : ∀ coins : List Bool, goodAt enc p q V_raw a 0 coins := fun _ => Or.inr (by
    simp only [pow_zero, one_mul, caiStateAt_zero, survivingY, List.all_nil, filter_true,
      card_univ, BitString.card, le_refl])
  have hcover : (univ.filter fun r : BitString ((m + 1) * (k * stride)) =>
        ¬ goodAt enc p q V_raw a (m + 1) (List.ofFn r)) ⊆
      (Finset.range (m + 1)).biUnion fun t =>
        univ.filter fun r : BitString ((m + 1) * (k * stride)) =>
          goodAt enc p q V_raw a t (List.ofFn r) ∧
            ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r) := by
    intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    by_contra hnone
    have hall : ∀ t ≤ m + 1, goodAt enc p q V_raw a t (List.ofFn r) := fun t ht => by
      induction t with
      | zero => exact hgood0 _
      | succ t ih =>
        by_contra hnt
        exact hnone (mem_biUnion.mpr ⟨t, mem_range.mpr (Nat.lt_of_succ_le ht),
          mem_filter.mpr ⟨mem_univ _, ih (Nat.le_of_succ_le ht), hnt⟩⟩)
    exact hr (hall (m + 1) le_rfl)
  have hsumAll :
      16 ^ k * #{r : BitString ((m + 1) * (k * stride)) |
          ¬ goodAt enc p q V_raw a (m + 1) (List.ofFn r)} ≤
        (m + 1) * 2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * (k * stride)) := by
    calc 16 ^ k * #{r : BitString ((m + 1) * (k * stride)) |
            ¬ goodAt enc p q V_raw a (m + 1) (List.ofFn r)}
        ≤ 16 ^ k * ∑ t ∈ Finset.range (m + 1),
            #{r : BitString ((m + 1) * (k * stride)) |
              goodAt enc p q V_raw a t (List.ofFn r) ∧
                ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r)} :=
          Nat.mul_le_mul_left _ ((Finset.card_le_card hcover).trans Finset.card_biUnion_le)
      _ = ∑ t ∈ Finset.range (m + 1),
            16 ^ k * #{r : BitString ((m + 1) * (k * stride)) |
              goodAt enc p q V_raw a t (List.ofFn r) ∧
                ¬ goodAt enc p q V_raw a (t + 1) (List.ofFn r)} := Finset.mul_sum _ _ _
      _ ≤ ∑ _t ∈ Finset.range (m + 1),
            2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * (k * stride)) :=
          Finset.sum_le_sum fun t ht =>
            card_filter_round_fail_le a hm hmZ hk hstride (Nat.lt_succ_iff.mp (mem_range.mp ht))
      _ = (m + 1) * 2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * (k * stride)) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_range]
          ring
  have hmul16 :
      16 ^ k * (16 * #{r : BitString ((m + 1) * (k * stride)) |
          ¬ goodAt enc p q V_raw a (m + 1) (List.ofFn r)}) ≤
        16 ^ k * 2 ^ ((m + 1) * (k * stride)) := by
    calc 16 ^ k * (16 * _) = 16 * (16 ^ k * _) := by ring
      _ ≤ 16 * ((m + 1) * 2 ^ mZ * 15 ^ k * 2 ^ ((m + 1) * (k * stride))) :=
          Nat.mul_le_mul_left _ hsumAll
      _ = (16 * (m + 1) * 2 ^ mZ * 15 ^ k) * 2 ^ ((m + 1) * (k * stride)) := by ring
      _ ≤ 16 ^ k * 2 ^ ((m + 1) * (k * stride)) := by
          rw [hk]
          exact Nat.mul_le_mul_right _ (cai_union_arith m mZ)
  exact Nat.le_of_mul_le_mul_left hmul16 (pow_pos (by decide) _)

private theorem card_filter_not_goodAt_le {enc : α ↪ List Bool} {p q : Polynomial ℕ}
    {V_raw : List Bool × List Bool → Bool} (a : α) :
    letI : DecidablePred (fun r : BitString ((caiCoinPoly p q).eval (enc a).length) =>
      ¬ goodAt enc p q V_raw a (p.eval (enc a).length + 1) (List.ofFn r)) :=
      Classical.decPred _
    16 * #{r : BitString ((caiCoinPoly p q).eval (enc a).length) |
      ¬ goodAt enc p q V_raw a (p.eval (enc a).length + 1) (List.ofFn r)} ≤
      2 ^ (caiCoinPoly p q).eval (enc a).length := by
  classical
  have heval := caiCoinPoly_eval p q (enc a).length
  have hcast := card_filter_ofFn_congr heval fun cs =>
    ¬ goodAt enc p q V_raw a (p.eval (enc a).length + 1) cs
  have haux := card_filter_not_goodAt_le_aux (enc := enc) (p := p) (q := q)
    (V_raw := V_raw) a rfl rfl rfl rfl
  refine (Nat.mul_le_mul_left 16 ?_).trans (haux.trans_eq (congrArg (2 ^ ·) heval.symm))
  convert hcast.le

private noncomputable def caiFn (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (x : α × List Bool) : Option Bool :=
  OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw)) (caiProgram enc p q x)

private theorem caiFn_eq (enc : α ↪ List Bool) (p q : Polynomial ℕ)
    (V_raw : List Bool × List Bool → Bool) (a : α) (coins : List Bool) :
    caiFn enc p q V_raw (a, coins) =
      let finalSt := caiStateAt enc p q V_raw a (p.eval (enc a).length + 1) coins
      if finalSt.result.isSome then finalSt.result
      else
        let hasY := OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
          (queryBit (encCaiOracleQuery (caiQueryY (caiRoundInputOf enc p q (a, coins))
            finalSt.sideZ)))
        if !hasY then some false else none := by
  change (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
    (caiProgram enc p q (a, coins))).run = _
  dsimp only [caiProgram, caiStateAt]
  simp only [OracleComp.interpret_bind, Id.run_bind]
  have hlenY : (caiRoundInputOf enc p q (a, coins)).lenY = p.eval (enc a).length := rfl
  rw [hlenY]
  by_cases hres : (OracleComp.interpret (m := Id) (languageOracle (caiOracle V_raw))
      (OracleComp.iterate (p.eval (enc a).length + 1)
        (caiRoundStepProgram (caiRoundInputOf enc p q (a, coins)))
        ⟨0, none, []⟩)).run.result.isSome
  · simp only [ite_eq_left hres, OracleComp.interpret_pure, Id.run_pure]
    dsimp only [Id.run] at hres ⊢
    rw [ite_eq_left hres]
  · simp only [ite_eq_right hres, OracleComp.interpret_map, Id.run_map]
    dsimp only [Id.run] at hres ⊢
    rw [ite_eq_right hres]

private theorem caiFn_isSome_of_goodAt {p q : Polynomial ℕ} {V_raw : List Bool × List Bool → Bool}
    {a : α} {coins : List Bool}
    (hr : goodAt enc p q V_raw a (p.eval (enc a).length + 1) coins) :
    (caiFn enc p q V_raw (a, coins)).isSome = true := by
  classical
  set m := p.eval (enc a).length with hm_def
  rw [caiFn_eq, ← hm_def]
  dsimp only
  rcases hr with hres | hYcard
  · simp only [hres, ↓reduceIte]
  · by_cases hres : (caiStateAt enc p q V_raw a (m + 1) coins).result.isSome
    · simp only [hres, ↓reduceIte]
    · simp only [hres, Bool.false_eq_true, ↓reduceIte]
      rw [interpret_queryBit_encCaiOracleQuery]
      have hYzero : (survivingY V_raw a enc m
          (caiStateAt enc p q V_raw a (m + 1) coins).sideZ).card = 0 := by
        rw [pow_add, pow_one, mul_assoc] at hYcard
        have hpos : 0 < 2 ^ m := pow_pos (by decide) _
        have : 2 * (survivingY V_raw a enc m
            (caiStateAt enc p q V_raw a (m + 1) coins).sideZ).card ≤ 1 := by nlinarith
        omega
      have hnoQ : ¬ caiQueryY (caiRoundInputOf enc p q (a, coins))
          (caiStateAt enc p q V_raw a (m + 1) coins).sideZ ∈
          {q' : CaiOracleQuery | caiQueryHolds V_raw q'} := by
        simp only [Set.mem_ofPred_eq, caiQueryHolds, caiQueryY, caiRoundInputOf,
          Bool.false_eq_true, ↓reduceIte, not_exists, not_and]
        intro y hyLen _ _ hyAll
        let yVec : BitString m := BitString.ofList m y
        have hyVec : List.ofFn yVec = y := BitString.ofFn_ofList hyLen
        have hyMem : yVec ∈ survivingY V_raw a enc m
            (caiStateAt enc p q V_raw a (m + 1) coins).sideZ := by
          simp only [survivingY, mem_filter, mem_univ, true_and, List.all_eq_true, hyVec]
          exact hyAll
        have hpos := Finset.card_pos.mpr ⟨yVec, hyMem⟩
        omega
      simp only [hnoQ, decide_false, Bool.not_false, ↓reduceIte, Option.isSome_some]

private theorem caiDecidesWithZeroError {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    {V_raw : List Bool × List Bool → Bool}
    (hagree : ∀ a w, V_raw (enc a, w) = V (a, w))
    (hS : IsS2PVerifier enc p q V A) :
    DecidesWithZeroError enc (caiCoinPoly p q) (caiFn enc p q V_raw) A := by
  classical
  intro a
  set m := p.eval (enc a).length with hm_def
  set totalCoins := (caiCoinPoly p q).eval (enc a).length
  constructor
  · intro r b hb
    rw [caiFn_eq, ← hm_def] at hb
    dsimp only at hb
    have hsound := caiStateAt_soundness hagree hS a (List.ofFn r) (m + 1)
    by_cases hres : (caiStateAt enc p q V_raw a (m + 1) (List.ofFn r)).result.isSome
    · simp only [hres, ↓reduceIte] at hb
      cases b
      · exact ⟨fun h => absurd h Bool.false_ne_true, fun ha => (hsound.2.2.2 hb ha).elim⟩
      · exact ⟨fun _ => hsound.2.2.1 hb, fun _ => rfl⟩
    · simp only [hres, Bool.false_eq_true, ↓reduceIte] at hb
      rw [interpret_queryBit_encCaiOracleQuery] at hb
      by_cases hY : caiQueryY (caiRoundInputOf enc p q (a, List.ofFn r))
          (caiStateAt enc p q V_raw a (m + 1) (List.ofFn r)).sideZ ∈
          {q' : CaiOracleQuery | caiQueryHolds V_raw q'}
      · simp only [hY, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
        exact nomatch hb
      · simp only [hY, decide_false, Bool.not_false, ↓reduceIte, Option.some.injEq] at hb
        subst hb
        exact ⟨fun h => absurd h Bool.false_ne_true, fun ha =>
          (hY (caiQueryY_holds_of_mem hagree hS ha (List.ofFn r) hsound.2.1)).elim⟩
  · have hfail_le : #{r : BitString totalCoins |
          (caiFn enc p q V_raw (a, List.ofFn r)).isSome ≠ true} ≤
        #{r : BitString totalCoins | ¬ goodAt enc p q V_raw a (m + 1) (List.ofFn r)} :=
      Finset.card_le_card fun r hr => by
        simp only [mem_filter, mem_univ, true_and] at hr ⊢
        exact fun hg => hr (caiFn_isSome_of_goodAt hg)
    have hfail16 : 16 * #{r : BitString totalCoins |
        (caiFn enc p q V_raw (a, List.ofFn r)).isSome ≠ true} ≤ 2 ^ totalCoins := by
      refine (Nat.mul_le_mul_left 16 hfail_le).trans ?_
      dsimp only [m, totalCoins]
      convert @card_filter_not_goodAt_le _ enc p q V_raw a
    have hsum : acceptCount (fun x => (caiFn enc p q V_raw x).isSome) a totalCoins +
        #{r : BitString totalCoins | (caiFn enc p q V_raw (a, List.ofFn r)).isSome ≠ true} =
        2 ^ totalCoins := by
      have hc := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset (BitString totalCoins)))
        fun r => (caiFn enc p q V_raw (a, List.ofFn r)).isSome = true
      simp only [← ne_eq] at hc
      convert hc using 2
      · rw [acceptCount]
      · rw [Finset.card_univ, BitString.card]
    omega

end CaiAlgorithm

/-! ### Main results: `S₂P ⊆ ZPP^NP`, `MA ⊆ ZPP^NP`, and `ZPP^NP ⊄ SIZE(O(n ^ k))` -/

/-- **Relativized Cai's theorem (verifier form):** every problem `A` with an `O`-oracle `S₂`
verifier `(p, q, V)` is decided in zero-error probabilistic polynomial time with some oracle
`O' ∈ NP^O`, uniformly across arbitrary instance encodings `enc` ([Cai][Cai2007]). -/
theorem exists_mem_NPWithOracle_and_mem_ZPPWithOracle_of_isS2PVerifier
    {O : Set (List Bool)} {p q : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle O V (encProd enc encBits) encBool)
    (hS : IsS2PVerifier enc p q V A) :
    ∃ O' ∈ NPWithOracle O encBits, A ∈ ZPPWithOracle O' enc := by
  obtain ⟨g, hg, hagree⟩ := hV.exists_bool_extension
  let V_raw : List Bool × List Bool → Bool := fun x => g (encProd encBits encBits x)
  have hagree' : ∀ a w, V_raw (enc a, w) = V (a, w) := fun a w => by
    simpa only [V_raw, encProd_apply, encBits_apply] using hagree (a, w)
  exact ⟨caiOracle V_raw, caiOracle_mem_NPWithOracle hg,
    ⟨caiCoinPoly p q, caiFn enc p q V_raw,
      ⟨caiProgram enc p q, (isOraclePPTOn_caiProgram enc p q).isOraclePolyTimeOn, fun _ => rfl⟩,
      caiDecidesWithZeroError hagree' hS⟩⟩

/-- **Cai's theorem (`S₂P ⊆ ZPP^(encCNF '' SAT)`):** every problem in `S₂P` is decided in
zero-error probabilistic polynomial time with the canonical `NP`-complete oracle
`encCNF '' SAT`, uniformly across arbitrary instance encodings `enc` ([Cai][Cai2007]). -/
theorem S2P_subset_ZPPWithOracle_image_SAT (enc : α ↪ List Bool) :
    S2P enc ⊆ ZPPWithOracle (encCNF '' SAT) enc := by
  intro B ⟨p, q, V, hV, hS⟩
  obtain ⟨O', hO', hBO'⟩ :=
    exists_mem_NPWithOracle_and_mem_ZPPWithOracle_of_isS2PVerifier
      (hV.computableInPolyTimeWithOracle ∅) hS
  rw [NPWithOracle_eq_NP empty_mem_P] at hO'
  exact (ZPPNP_eq_ZPPWithOracle_image_SAT enc).subset (mem_ZPPNP.mpr ⟨O', hO', hBO'⟩)

/-- **Cai's theorem (`S₂P ⊆ ZPP^NP`):** every problem in symmetric alternation is decided in
zero-error probabilistic polynomial time with an `NP` oracle ([Cai][Cai2007]). -/
theorem S2P_subset_ZPPNP (enc : α ↪ List Bool) : S2P enc ⊆ ZPPNP enc :=
  (S2P_subset_ZPPWithOracle_image_SAT enc).trans
    (ZPPNP_eq_ZPPWithOracle_image_SAT enc).superset

/-- **`MA ⊆ ZPP^NP`**, combining Russell–Sundaram (`MA ⊆ S₂P`) with Cai's theorem
([Cai][Cai2007]). -/
theorem MA_subset_ZPPNP (enc : α ↪ List Bool) : MA enc ⊆ ZPPNP enc :=
  (MA_subset_S2P (enc := enc)).trans (S2P_subset_ZPPNP enc)

/-- **`BPP ⊆ ZPP^NP`** (via `Oracle/ZPPNP`'s Zachos–Heller theorem `BPP ⊆ ZPP^(encCNF '' SAT)`). -/
theorem BPP_subset_ZPPNP (enc : α ↪ List Bool) : BPP enc ⊆ ZPPNP enc :=
  (BPP_subset_ZPPWithOracle_image_SAT enc).trans (ZPPNP_eq_ZPPWithOracle_image_SAT enc).superset

/-- **Unconditional fixed-polynomial Boolean circuit lower bound in `ZPP^NP`:** for every
`k : ℕ`, `ZPP^NP ⊄ SIZE(O(n ^ k))` ([Cai][Cai2007]). -/
theorem exists_mem_ZPPNP_notMem_SIZE (k : ℕ) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ZPPNP encBits ∧
      ∀ c, L ∉ Cslib.Circuits.Boolean.SIZE fun n => c * (n + 1) ^ k := by
  obtain ⟨L, hLS2P, hLnot⟩ := exists_mem_S2P_notMem_SIZE k
  exact ⟨L, S2P_subset_ZPPNP encBits hLS2P, hLnot⟩

end Cslib.Complexity

