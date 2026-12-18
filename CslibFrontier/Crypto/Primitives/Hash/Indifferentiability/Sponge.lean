/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeBasic
import CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeInv

import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Probability.PMF.UniformExtend
import CslibFrontier.Probability.PMF.WeightedCoupling
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases

/-!
# Sponge Construction Indifferentiability

This module proves fixed-output-length (`k + 1` rate blocks) indifferentiability upper bounds for
the sponge construction with any non-empty injective padding whose last block is nonzero
(`IsSpongePadding`, instantiated with `Cslib.BitString.pad10star`, which is *not* prefix-free)
after [BertoniDaemenPeetersVanAssche2008] (#5293):

* **Random Transformation (`spongeRF_indifferentiable`)**: distinguishing advantage at most
  `Q² / |C|` for total primitive-call budget `Q` and fixed `k + 1` rate-block output.
* **Random Permutation (`spongeRP_indifferentiable`)**: distinguishing advantage at most
  `Q² / |C| + Q (Q - 1) / (2 |R| |C|)` (proved via the sharper bound `Q² / |C|`) for bidirectional
  `(P, P⁻¹)` queries of total budget `Q` and fixed `k + 1` rate-block output.

Both theorems share a single weighted consistency proof (`spongeCoupled_weighted`) over the unified
two-phase coupling from `CslibFrontier.Crypto.Primitives.Hash.Indifferentiability.SpongeSim` and
`SpongeInv` (imported privately so internal coupling invariants are not re-exported).

## Scope

* **Fixed-output-length model (not VOF/XOF):** `spongeRF_indifferentiable`,
  `spongeRP_indifferentiable`, `spongeRF_pad10star_indifferentiable`, and
  `spongeRP_pad10star_indifferentiable` model fixed `Fin (k + 1) → R` outputs (`k + 1` rate blocks)
  rather than arbitrary-length variable-output / extendable-output functions (VOF/XOF).
* **Information-theoretic / query-bounded model:** These bounds hold against arbitrary probabilistic
  distinguishers of primitive-call cost at most `Q` (`IndiffDistinguisher.CostBounded`), with no
  computational runtime assumption on `D` or `padInv`.
* **Simulator efficiency witness:** `simSpongeRF_queryBounded` and `simSpongeRP_queryBounded`
  certify `IndiffSimulator.QueryBounded 1` (at most `1` ideal-functionality `F`-query **per
  `P`-call**, ignoring private uniform draws).
* **Citation status (unregistered steps):** Tracked under `#5293`;
  `[BertoniDaemenPeetersVanAssche2008]` is cited as background from bibliographic metadata in
  `references.bib` only, without primary PDF inspection, internal theorem/page locators, or
  `CslibFrontierResults/` entries.

## Main results

* `Cslib.Crypto.spongeRF_indifferentiable`: random-transformation sponge indifferentiability bound
  `Q² / |C|`.
* `Cslib.Crypto.spongeRP_indifferentiable`: random-permutation sponge indifferentiability bound
  `Q² / |C| + Q (Q - 1) / (2 |R| |C|)`.
* `Cslib.Crypto.spongeRF_pad10star_indifferentiable`: random-transformation instantiation with
  `Cslib.BitString.pad10star`.
* `Cslib.Crypto.spongeRP_pad10star_indifferentiable`: random-permutation instantiation with
  `Cslib.BitString.pad10star`.

## References

* [G. Bertoni, J. Daemen, M. Peeters, and G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.OracleComp Cslib.Probability Cslib.Crypto.Sponge Cslib.RandomPermutation
open scoped ENNReal

section SpongeWeighted

/-! ### Weight function and pending-count transitions -/

private noncomputable def spongeWeight {M R C : Type} [AddGroup R] [Fintype R] [Zero C] [Fintype C]
    [DecidableEq R] [DecidableEq C] {k : ℕ} (pad : M → List R)
    (st : SpongeCoupledState M R C k) : ℝ≥0∞ :=
  (Fintype.card (R × C) : ℝ≥0∞) ^ st.table.length *
    (Fintype.card R : ℝ≥0∞) ^ spongePending pad st

private theorem spongeCard_inv_mul_prod {R C : Type} [Fintype R]
    [Fintype C] [Nonempty C] :
    (Fintype.card C : ℝ≥0∞)⁻¹ * (Fintype.card (R × C) : ℝ≥0∞) = (Fintype.card R : ℝ≥0∞) := by
  rw [Fintype.card_prod, Nat.cast_mul, mul_left_comm,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
    mul_one]

private theorem spongeCard_inv_mul_rc {R C : Type} [Fintype R] [Nonempty R]
    [Fintype C] [Nonempty C] :
    (Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ * (Fintype.card (R × C) : ℝ≥0∞) = 1 := by
  rw [mul_assoc, spongeCard_inv_mul_prod,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

private theorem spongeFilter_length_flip_one {α β : Type}
    {l : List (α × β)} (hnd : l.Pairwise (fun a b => a.1 ≠ b.1))
    {P Q : α × β → Bool} {p : α × β} (hp : p ∈ l) (hP : P p = true) (hQ : Q p = false)
    (hother : ∀ q ∈ l, q.1 ≠ p.1 → Q q = P q) :
    (l.filter Q).length + 1 = (l.filter P).length := by
  induction l with
  | nil => exact absurd hp List.not_mem_nil
  | cons a rest ih =>
    rcases List.pairwise_cons.mp hnd with ⟨ha, hrest⟩
    rcases List.mem_cons.mp hp with rfl | hr
    · have hflt : rest.filter Q = rest.filter P :=
        List.filter_congr fun q hq => hother q (List.mem_cons_of_mem _ hq) (Ne.symm (ha q hq))
      simp [hP, hQ, hflt]
    · have hne : a.1 ≠ p.1 := ha p hr
      have haeq := hother a List.mem_cons_self hne
      have hih := ih hrest hr (fun q hq => hother q (List.mem_cons_of_mem _ hq))
      simp only [List.filter_cons, haeq]
      cases P a <;> simp <;> omega

private theorem spongeWalk_cons_fwd_isNone_of_ne {M R C : Type} [DecidableEq M]
    [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hx : st.table.lookup x = none) (hfresh : ¬spongeTouchedCap st.table y.2)
    {m' : M} {j' : Fin (k + 1)}
    (hne : ∀ prevR pref, st.capTree x.2 = some (prevR, pref) →
      pad m' ++ List.replicate j'.val 0 ≠ pref ++ [-prevR + x.1]) :
    (spongeWalk ((x, y) :: st.table) (0, 0) (pad m' ++ List.replicate j'.val 0)).isNone =
      (spongeWalk st.table (0, 0) (pad m' ++ List.replicate j'.val 0)).isNone := by
  cases hw : spongeWalk st.table (0, 0) (pad m' ++ List.replicate j'.val 0) with
  | some v => simp [spongeWalk_cons_preserve hx hw]
  | none =>
    cases hw2 : spongeWalk ((x, y) :: st.table) (0, 0) (pad m' ++ List.replicate j'.val 0) with
    | none => rfl
    | some v =>
      rcases spongeWalk_cons_fwd hinv hfresh hw2 with hold | ⟨pR, pr, hct', hblks', _⟩
      · rw [hw] at hold
        cases hold
      · exact absurd hblks' (hne pR pr hct')

private theorem spongeWalk_cons_fwd_isNone_other {M R C : Type} [DecidableEq M]
    [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    (hpad : IsSpongePadding pad) {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hx : st.table.lookup x = none) (hfresh : ¬spongeTouchedCap st.table y.2)
    {prevR : R} {pref : List R} {m : M} {j : Fin (k + 1)}
    (hct : st.capTree x.2 = some (prevR, pref))
    (hblks : pad m ++ List.replicate j.val 0 = pref ++ [-prevR + x.1])
    {m' : M} {j' : Fin (k + 1)} (hne : (m', j') ≠ (m, j)) :
    (spongeWalk ((x, y) :: st.table) (0, 0) (pad m' ++ List.replicate j'.val 0)).isNone =
      (spongeWalk st.table (0, 0) (pad m' ++ List.replicate j'.val 0)).isNone :=
  spongeWalk_cons_fwd_isNone_of_ne hinv hx hfresh fun pR pr hct' hblks' => by
    rw [hct] at hct'
    cases hct'
    obtain ⟨rfl, hj⟩ := spongePad_replicate_inj hpad (hblks'.trans hblks.symm)
    exact hne (Prod.ext rfl (Fin.ext hj))

private theorem spongePending_cons_fwd_nondecode {M R C : Type} [DecidableEq M]
    [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hx : st.table.lookup x = none) (hfresh : ¬spongeTouchedCap st.table y.2)
    (hnodec : ∀ prevR pref m (j : Fin (k + 1)), st.capTree x.2 = some (prevR, pref) →
      pad m ++ List.replicate j.val 0 ≠ pref ++ [-prevR + x.1])
    (ct' : C → Option (R × List R)) (b' : Bool) :
    spongePending pad { st with table := (x, y) :: st.table, capTree := ct', bad := b' } =
      spongePending pad st := by
  unfold spongePending
  congr 1
  refine List.filter_congr fun ⟨⟨m, j⟩, _⟩ _ => ?_
  exact spongeWalk_cons_fwd_isNone_of_ne hinv hx hfresh fun pR pr hct => hnodec pR pr m j hct

private theorem spongePending_cons_fwd_decode_hit {M R C : Type} [DecidableEq M]
    [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    (hpad : IsSpongePadding pad) {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hx : st.table.lookup x = none) (hfresh : ¬spongeTouchedCap st.table y.2)
    {prevR : R} {pref : List R} {m : M} {j : Fin (k + 1)} {yr : R}
    (hct : st.capTree x.2 = some (prevR, pref))
    (hblks : pad m ++ List.replicate j.val 0 = pref ++ [-prevR + x.1])
    (hc : st.cacheF.lookup (m, j) = some yr) (ct' : C → Option (R × List R)) (b' : Bool) :
    spongePending pad { st with table := (x, y) :: st.table, capTree := ct', bad := b' } + 1 =
      spongePending pad st := by
  have hold_none : spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) = none := by
    rw [hblks, spongeWalk_concat, hinv.capTree_walk x.2 prevR pref hct]
    simp [add_neg_cancel_left, hx]
  have hnew_some : spongeWalk ((x, y) :: st.table) (0, 0) (pad m ++ List.replicate j.val 0) =
      some y := by
    rw [hblks, spongeWalk_concat,
      spongeWalk_cons_preserve hx (hinv.capTree_walk x.2 prevR pref hct)]
    simp [add_neg_cancel_left]
  unfold spongePending
  refine spongeFilter_length_flip_one hinv.cacheF_nodup (List.mem_of_lookup_eq_some hc)
    (by simp [hold_none]) (by simp [hnew_some]) fun ⟨⟨m', j'⟩, _⟩ _ hne =>
    spongeWalk_cons_fwd_isNone_other hpad hinv hx hfresh hct hblks hne

private theorem spongePending_cons_fwd_decode_miss {M R C : Type} [DecidableEq M]
    [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    (hpad : IsSpongePadding pad) {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hx : st.table.lookup x = none) (hfresh : ¬spongeTouchedCap st.table y.2)
    {prevR : R} {pref : List R} {m : M} {j : Fin (k + 1)} {yr : R}
    (hct : st.capTree x.2 = some (prevR, pref))
    (hblks : pad m ++ List.replicate j.val 0 = pref ++ [-prevR + x.1])
    (hc : st.cacheF.lookup (m, j) = none) (ct' : C → Option (R × List R)) (b' : Bool) :
    spongePending pad
      { st with cacheF := ((m, j), yr) :: st.cacheF,
                table := (x, y) :: st.table, capTree := ct', bad := b' } =
      spongePending pad st := by
  have hnew_some : spongeWalk ((x, y) :: st.table) (0, 0) (pad m ++ List.replicate j.val 0) =
      some y := by
    rw [hblks, spongeWalk_concat,
      spongeWalk_cons_preserve hx (hinv.capTree_walk x.2 prevR pref hct)]
    simp [add_neg_cancel_left]
  unfold spongePending
  simp only [List.filter_cons, hnew_some, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
  congr 1
  exact List.filter_congr fun ⟨⟨m', j'⟩, _⟩ hq =>
    spongeWalk_cons_fwd_isNone_other hpad hinv hx hfresh hct hblks
      (Ne.symm (bne_iff_ne.mp (List.lookup_eq_none_iff.mp hc _ hq)))

private theorem spongePending_cons_inv {M R C : Type} [DecidableEq M]
    [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    {x y : R × C} (hfresh : ¬spongeTouchedCap st.table x.2) (b' : Bool) :
    spongePending pad { st with table := (x, y) :: st.table, bad := b' } =
      spongePending pad st := by
  unfold spongePending
  congr 1
  exact List.filter_congr fun ⟨⟨m', j'⟩, _⟩ _ => by
    dsimp only; rw [spongeWalk_cons_inv hinv hfresh]

private theorem spongeFillMsg_apply_eq_pow_inv {M R : Type} [DecidableEq M]
    [Fintype R] [Nonempty R] {k : ℕ} (c : List ((M × Fin (k + 1)) × R)) (m : M)
    (d : Fin (k + 1) → R) (hagree : ∀ j r, c.lookup (m, j) = some r → d j = r) :
    spongeFillMsg c m d =
      (Fintype.card R : ℝ≥0∞)⁻¹ ^
        (Finset.univ.filter fun j : Fin (k + 1) => (c.lookup (m, j)).isNone).card := by
  rw [spongeFillMsg, Probability.PMF.pi_apply, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun j _ => ?_
  cases hl : c.lookup (m, j) with
  | some r => simp [hagree j r hl]
  | none => simp

private theorem spongePending_stepH {M R C : Type} [DecidableEq M]
    [AddGroup R] [Zero C] [DecidableEq R] [DecidableEq C] {k : ℕ} {pad : M → List R}
    {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    (m : M) (d : Fin (k + 1) → R) :
    spongePending pad (spongeStepH st m d) =
      spongePending pad st +
        (Finset.univ.filter fun j : Fin (k + 1) => (st.cacheF.lookup (m, j)).isNone).card := by
  let P : (M × Fin (k + 1)) × R → Bool := fun ((m', j'), _) =>
    (spongeWalk st.table (0, 0) (pad m' ++ List.replicate j'.val 0)).isNone
  let step := fun (acc : List ((M × Fin (k + 1)) × R)) (j : Fin (k + 1)) =>
    match acc.lookup (m, j) with | some _ => acc | none => ((m, j), d j) :: acc
  have hfold : ∀ (js : List (Fin (k + 1))) (acc : List ((M × Fin (k + 1)) × R)),
      js.Nodup → (∀ j ∈ js, acc.lookup (m, j) = none →
        spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) = none) →
      ((js.foldl step acc).filter P).length =
        (acc.filter P).length + (js.filter fun j => (acc.lookup (m, j)).isNone).length := by
    intro js
    induction js with
    | nil =>
      intro acc _ _
      simp
    | cons j₀ js ih =>
      intro acc hnd hnone
      rcases List.nodup_cons.mp hnd with ⟨hj₀, hnd_js⟩
      rw [List.foldl_cons, List.filter_cons]
      have hother : ∀ j ∈ js, (step acc j₀).lookup (m, j) = acc.lookup (m, j) := fun j hj => by
        dsimp only [step]
        cases acc.lookup (m, j₀) with
        | some _ => rfl
        | none =>
          have hne : (m, j) ≠ (m, j₀) := fun h => hj₀ ((Prod.mk.inj h).2 ▸ hj)
          rw [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]
      have hih := ih (step acc j₀) hnd_js fun j hj hl =>
        hnone j (List.mem_cons_of_mem _ hj) (hother j hj ▸ hl)
      have hflt : (js.filter fun j => ((step acc j₀).lookup (m, j)).isNone) =
          (js.filter fun j => (acc.lookup (m, j)).isNone) :=
        List.filter_congr fun j hj => by rw [hother j hj]
      rw [hih, hflt]
      dsimp only [step]
      cases hlu : acc.lookup (m, j₀) with
      | some _ => simp
      | none =>
        have hp : P ((m, j₀), d j₀) = true := by simp [P, hnone j₀ List.mem_cons_self hlu]
        simp [hp]; omega
  have hnone0 : ∀ j ∈ List.finRange (k + 1), st.cacheF.lookup (m, j) = none →
      spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) = none := fun j _ hl => by
    cases hw : spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0) with
    | none => rfl
    | some v => have := hinv.completed_eq_cache m j v hw; rw [hl] at this; cases this
  have hcard : ((List.finRange (k + 1)).filter fun j => (st.cacheF.lookup (m, j)).isNone).length =
      (Finset.univ.filter fun j : Fin (k + 1) => (st.cacheF.lookup (m, j)).isNone).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (k + 1)).filter _)]
    congr 1
    ext j
    simp
  rw [spongePending, spongeStepH, spongeInsertMissing, ← hcard]
  exact hfold (List.finRange (k + 1)) st.cacheF (List.nodup_finRange (k + 1)) hnone0

/-! ### Uniform-draw weighted cancellation helpers -/

open scoped Classical in
private theorem spongeWeighted_uniformRC_single {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (eval : PermQuery (R × C) → R × C)
    (y0 : R × C) (st : SpongeCoupledState M R C k)
    (F : R × C → SpongeCoupledState M R C k) (c : ℝ≥0∞)
    (g : (R × C) × SpongeCoupledState M R C k → ℝ≥0∞)
    (hg : spongeConsistent pad eval (F y0) → g (y0, F y0) ≤ c * spongeWeight pad (F y0))
    (hwt : spongeConsistent pad eval (F y0) →
      (Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ * spongeWeight pad (F y0) =
        spongeWeight pad st) :
    let step := (PMF.uniformOfFintype R).bind fun yr =>
      (PMF.uniformOfFintype C).map fun yc => ((yr, yc), F (yr, yc))
    Probability.PMF.weightedSupportSum step
        (fun y => spongeConsistent pad eval y.2 ∧ y.1 = y0) g ≤
      c * spongeWeight pad st := by
  intro step
  refine (Probability.PMF.weightedSupportSum_bind_le (PMF.uniformOfFintype R)
    (fun yr => (PMF.uniformOfFintype C).map fun yc => ((yr, yc), F (yr, yc)))
    (fun yr => yr = y0.1) (fun y => spongeConsistent pad eval y.2 ∧ y.1 = y0) g
    (fun _ => c * spongeWeight pad st * (Fintype.card R : ℝ≥0∞))
    (fun yr _ y hy hq => by
      supp_cases hy with ⟨yc, rfl⟩
      exact congrArg Prod.fst hq.2)
    (fun yr _ hyr => ?_)).trans ?_
  · subst hyr
    refine Probability.PMF.weightedSupportSum_uniformOfFintype_map_le _ _ g y0.2 _
      (fun yc hne hq => hne (congrArg Prod.snd hq.2)) fun hq => ?_
    have hcons : spongeConsistent pad eval (F y0) := by simpa using hq.1
    refine (hg hcons).trans_eq ?_
    calc
      c * spongeWeight pad (F y0)
          = c * ((Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card R : ℝ≥0∞) *
              ((Fintype.card C : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞) *
                spongeWeight pad (F y0))) := by
            rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
                (ENNReal.natCast_ne_top _),
              ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
                (ENNReal.natCast_ne_top _),
              one_mul, one_mul]
      _ = (c * ((Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ *
            spongeWeight pad (F y0))) * (Fintype.card R : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞) := by
          ring
      _ = c * spongeWeight pad st * (Fintype.card R : ℝ≥0∞) * (Fintype.card C : ℝ≥0∞) := by
          rw [hwt hcons]
  · unfold Probability.PMF.weightedSupportSum
    rw [tsum_eq_single y0.1]
    · simp only [↓reduceIte, PMF.uniformOfFintype_apply]
      rw [mul_left_comm, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _),
        mul_one]
    · intro yr hyr
      simp [hyr]

/-! ### Shared forward-step weighted lemma (reused by Phase 1 AND Phase 2) -/

open scoped Classical in
private theorem spongeFwdStep_weighted_decode {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C) (x : R × C) (st : SpongeCoupledState M R C k)
    (hc : spongeConsistent pad eval st) (prevR : R) (pref : List R) (m : M) (j : Fin (k + 1))
    (hl : st.table.lookup x = none) (hct : st.capTree x.2 = some (prevR, pref))
    (hdec : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) = some (m, j))
    (c : ℝ≥0∞) (g : (R × C) × SpongeCoupledState M R C k → ℝ≥0∞)
    (hg : ∀ y ∈ (spongeCoupledFwdStep k padInv x st).support,
      spongeConsistent pad eval y.2 → y.1 = eval (.forward x) → g y ≤ c * spongeWeight pad y.2) :
    Probability.PMF.weightedSupportSum (spongeCoupledFwdStep k padInv x st)
        (fun y => spongeConsistent pad eval y.2 ∧ y.1 = eval (.forward x)) g ≤
      c * spongeWeight pad st := by
  have hblks : pad m ++ List.replicate j.val 0 = pref ++ [-prevR + x.1] :=
    ((spongeDecodePos_eq_some_iff hpad hpadInv k _ m j).mp hdec).symm
  cases hcm : st.cacheF.lookup (m, j) with
  | some yr =>
    have hstep : spongeCoupledFwdStep k padInv x st = (PMF.uniformOfFintype C).map fun yc =>
        ((yr, yc), spongeStepFwdOnTree st x (pref ++ [-prevR + x.1]) (yr, yc)) := by
      simp [spongeCoupledFwdStep, hl, hct, hdec, hcm]
    rw [hstep]
    refine Probability.PMF.weightedSupportSum_uniformOfFintype_map_le _ _ g
      (eval (.forward x)).2 _ (fun yc hne hq => hne (congrArg Prod.snd hq.2)) fun hq => ?_
    have hfr : ¬spongeTouchedCap st.table (eval (.forward x)).2 := by
      rw [← spongeTouchedCapBool_eq_true_iff]
      have hxb := hq.1.1
      simp only [spongeStepFwdOnTree, hc.1, Bool.false_or] at hxb
      simp [hxb]
    have hp := spongePending_cons_fwd_decode_hit hpad hc.2.1 (y := (yr, (eval (.forward x)).2))
      hl hfr hct hblks hcm
      (spongeUpdateCapTree st.capTree (yr, (eval (.forward x)).2) (pref ++ [-prevR + x.1]))
      (st.bad || spongeTouchedCapBool st.table (eval (.forward x)).2)
    refine (hg _ (hstep ▸ by simp) hq.1 hq.2).trans_eq ?_
    unfold spongeWeight
    simp only [spongeStepFwdOnTree, List.length_cons, pow_succ']
    calc
      c * ((Fintype.card (R × C) : ℝ≥0∞) * (Fintype.card (R × C) : ℝ≥0∞) ^ st.table.length *
            (Fintype.card R : ℝ≥0∞) ^ spongePending pad _)
          = c * ((Fintype.card (R × C) : ℝ≥0∞) ^ st.table.length *
              ((Fintype.card R : ℝ≥0∞) * (Fintype.card R : ℝ≥0∞) ^ spongePending pad _)) *
              (Fintype.card C : ℝ≥0∞) := by
            rw [Fintype.card_prod, Nat.cast_mul]
            ring
      _ = c * spongeWeight pad st * (Fintype.card C : ℝ≥0∞) := by
            rw [← pow_succ', hp]
            rfl
  | none =>
    have hstep : spongeCoupledFwdStep k padInv x st = (PMF.uniformOfFintype R).bind fun yr =>
        (PMF.uniformOfFintype C).map fun yc =>
          ((yr, yc), spongeStepFwdDecodeMiss st x (pref ++ [-prevR + x.1]) m j (yr, yc)) := by
      simp [spongeCoupledFwdStep, hl, hct, hdec, hcm]
    rw [hstep]
    refine spongeWeighted_uniformRC_single eval (eval (.forward x)) st _ c g
      (fun hcons => hg _ (hstep ▸ by
        simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
          PMF.mem_support_uniformOfFintype, true_and]
        exact ⟨(eval (.forward x)).1, (eval (.forward x)).2, rfl⟩) hcons rfl) fun hcons => ?_
    have hfr : ¬spongeTouchedCap st.table (eval (.forward x)).2 := by
      rw [← spongeTouchedCapBool_eq_true_iff]
      have hxb := hcons.1
      simp only [spongeStepFwdDecodeMiss, hc.1, Bool.false_or] at hxb
      simp [hxb]
    have hp := spongePending_cons_fwd_decode_miss hpad hc.2.1 hl hfr hct hblks hcm
      (yr := (eval (.forward x)).1)
      (spongeUpdateCapTree st.capTree (eval (.forward x)) (pref ++ [-prevR + x.1]))
      (st.bad || spongeTouchedCapBool st.table (eval (.forward x)).2)
    unfold spongeWeight
    simp only [spongeStepFwdDecodeMiss, List.length_cons, pow_succ', hp]
    rw [← mul_assoc, ← mul_assoc, spongeCard_inv_mul_rc, one_mul]

private theorem spongeWeight_step_nondecode {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {st : SpongeCoupledState M R C k} (hinv : SpongeGoodInv pad st)
    (hs : st.bad = false) {x y : R × C} (hl : st.table.lookup x = none)
    (hnodec : ∀ prevR pref m (j : Fin (k + 1)), st.capTree x.2 = some (prevR, pref) →
      pad m ++ List.replicate j.val 0 ≠ pref ++ [-prevR + x.1])
    (ct' : C → Option (R × List R))
    (hb : (st.bad || spongeTouchedCapBool st.table y.2) = false) :
    (Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card C : ℝ≥0∞)⁻¹ *
      spongeWeight pad
        { st with table := (x, y) :: st.table, capTree := ct',
                  bad := st.bad || spongeTouchedCapBool st.table y.2 } = spongeWeight pad st := by
  have hfr : ¬spongeTouchedCap st.table y.2 := by
    rw [← spongeTouchedCapBool_eq_true_iff]
    simp only [hs, Bool.false_or] at hb
    simp [hb]
  have hp := spongePending_cons_fwd_nondecode hinv hl hfr hnodec ct'
    (st.bad || spongeTouchedCapBool st.table y.2)
  unfold spongeWeight
  simp only [List.length_cons, pow_succ', hp]
  rw [← mul_assoc, ← mul_assoc, spongeCard_inv_mul_rc, one_mul]

open scoped Classical in
private theorem spongeFwdStep_weighted {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C) (x : R × C) (st : SpongeCoupledState M R C k)
    (hc : spongeConsistent pad eval st) (c : ℝ≥0∞)
    (g : (R × C) × SpongeCoupledState M R C k → ℝ≥0∞)
    (hg : ∀ y ∈ (spongeCoupledFwdStep k padInv x st).support,
      spongeConsistent pad eval y.2 → y.1 = eval (.forward x) → g y ≤ c * spongeWeight pad y.2) :
    Probability.PMF.weightedSupportSum (spongeCoupledFwdStep k padInv x st)
        (fun y => spongeConsistent pad eval y.2 ∧ y.1 = eval (.forward x)) g ≤
      c * spongeWeight pad st := by
  cases hl : st.table.lookup x with
  | some y =>
    have hstep : spongeCoupledFwdStep k padInv x st = PMF.pure (y, st) := by
      simp [spongeCoupledFwdStep, hl]
    rw [hstep, Probability.PMF.weightedSupportSum_pure]
    split_ifs with h
    · exact hg _ (hstep ▸ by simp) h.1 h.2
    · exact zero_le
  | none =>
    cases hct : st.capTree x.2 with
    | none =>
      have hstep : spongeCoupledFwdStep k padInv x st = (PMF.uniformOfFintype R).bind fun yr =>
          (PMF.uniformOfFintype C).map fun yc =>
            ((yr, yc), spongeStepFwdOffTree st x (yr, yc)) := by
        simp [spongeCoupledFwdStep, hl, hct]
      rw [hstep]
      exact spongeWeighted_uniformRC_single eval (eval (.forward x)) st _ c g
        (fun hcons => hg _ (hstep ▸ by
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
            PMF.mem_support_uniformOfFintype, true_and]
          exact ⟨(eval (.forward x)).1, (eval (.forward x)).2, rfl⟩) hcons rfl) fun hcons =>
        spongeWeight_step_nondecode hc.2.1 hc.1 hl
          (fun _ _ _ _ h => by rw [hct] at h; cases h) st.capTree hcons.1
    | some pair =>
      rcases pair with ⟨prevR, pref⟩
      cases hdec : spongeDecodePos k padInv (pref ++ [-prevR + x.1]) with
      | none =>
        have hstep : spongeCoupledFwdStep k padInv x st = (PMF.uniformOfFintype R).bind fun yr =>
            (PMF.uniformOfFintype C).map fun yc =>
              ((yr, yc), spongeStepFwdOnTree st x (pref ++ [-prevR + x.1]) (yr, yc)) := by
          simp [spongeCoupledFwdStep, hl, hct, hdec]
        rw [hstep]
        exact spongeWeighted_uniformRC_single eval (eval (.forward x)) st _ c g
          (fun hcons => hg _ (hstep ▸ by
            simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
              PMF.mem_support_uniformOfFintype, true_and]
            exact ⟨(eval (.forward x)).1, (eval (.forward x)).2, rfl⟩) hcons rfl) fun hcons =>
          spongeWeight_step_nondecode hc.2.1 hc.1 hl (fun _ _ m j h1 h2 => by
            rw [hct] at h1
            cases h1
            have := (spongeDecodePos_eq_some_iff hpad hpadInv k _ m j).mpr h2.symm
            rw [hdec] at this
            cases this) _ hcons.1
      | some mj =>
        exact spongeFwdStep_weighted_decode hpad hpadInv eval x st hc prevR pref mj.1 mj.2
          hl hct hdec c g hg

/-! ### Phase 2 weighted consistency -/

open scoped Classical in
private theorem spongePhase2Blocks_weighted {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C) (cur : R × C) (suf : List R)
    (st : SpongeCoupledState M R C k) (hc : spongeConsistent pad eval st)
    (g : SpongeCoupledState M R C k → ℝ≥0∞)
    (hg : ∀ x ∈ ((spongePhase2Blocks k padInv cur suf).run st).support,
      spongeConsistent pad eval x.2 → g x.2 ≤ spongeWeight pad x.2) :
    Probability.PMF.weightedSupportSum ((spongePhase2Blocks k padInv cur suf).run st)
        (fun x => spongeConsistent pad eval x.2) (fun x => g x.2) ≤
      spongeWeight pad st := by
  induction suf generalizing cur st with
  | nil =>
    simp only [spongePhase2Blocks, StateT.run_pure, PMF.monad_pure_eq_pure,
      Probability.PMF.weightedSupportSum_pure]
    split_ifs
    exact hg (cur, st) (by simp [spongePhase2Blocks, StateT.run_pure]) hc
  | cons b bs ih =>
    simp only [spongePhase2Blocks, StateT.run_bind, PMF.monad_bind_eq_bind]
    refine (Probability.PMF.weightedSupportSum_bind_le _ _
      (fun y : (R × C) × SpongeCoupledState M R C k =>
        spongeConsistent pad eval y.2 ∧ y.1 = eval (.forward (cur.1 + b, cur.2)))
      (fun x : (R × C) × SpongeCoupledState M R C k => spongeConsistent pad eval x.2)
      (fun x => g x.2) (fun y => spongeWeight pad y.2)
      (fun y hy1 x hx2 hxcons => by
        have hg1 := spongeFwdStep_grow k padInv (cur.1 + b, cur.2) st y hy1
        have hg2 := spongePhase2Blocks_grow k padInv y.1 bs y.2 x hx2
        have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb => by
          have hxb := hxcons.1
          rw [hg2.2.1 hb] at hxb
          exact Bool.noConfusion hxb
        have hyinv := spongeFwdStep_preserves_goodInv hpad hpadInv (cur.1 + b, cur.2) st
          hc.1 hc.2.1 y.1 y.2 hy1 hybad
        exact ⟨⟨hybad, hyinv, fun e he => hxcons.2.2.1 e (hg2.2.2.1 e he),
            fun e he => hxcons.2.2.2 e (hg2.2.2.2.1 e he)⟩,
          (hxcons.2.2.1 _ (hg2.2.2.1 _ hg1.2.2.2.1)).symm⟩)
      (fun y hy1 hy =>
        ih y.1 y.2 hy.1 fun x hx2 hxcons =>
          hg x ((PMF.mem_support_bind_iff _ _ _).mpr ⟨y, hy1, hx2⟩) hxcons)).trans ?_
    simpa only [one_mul] using spongeFwdStep_weighted hpad hpadInv eval (cur.1 + b, cur.2)
      st hc 1 (fun y => spongeWeight pad y.2) fun _ _ _ _ => by rw [one_mul]

private theorem spongePhase2All_cons_pending {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    {m : M} {ms : List M} {st : SpongeCoupledState M R C k}
    (hs : st.bad = false) (hinv : SpongeGoodInv pad st)
    (hpend : ∀ m' (j : Fin (k + 1)), (st.cacheF.lookup (m', j)).isSome →
      (spongeWalk st.table (0, 0) (pad m' ++ List.replicate j.val 0)).isNone → m' ∈ m :: ms)
    {y : (R × C) × SpongeCoupledState M R C k}
    (hy1 : y ∈ ((spongePhase2Blocks k padInv (0, 0) (pad m ++ List.replicate k 0)).run st).support)
    (hybad : y.2.bad = false) :
    ∀ m' (j : Fin (k + 1)), (y.2.cacheF.lookup (m', j)).isSome →
      (spongeWalk y.2.table (0, 0) (pad m' ++ List.replicate j.val 0)).isNone → m' ∈ ms := by
  obtain ⟨hyinv, hypre⟩ := spongePhase2Blocks_preserves_goodInv hpad hpadInv (pref := [])
    (suf := pad m ++ List.replicate k 0) hs hinv rfl hy1 hybad
  have hgrow := spongePhase2Blocks_grow k padInv (0, 0) (pad m ++ List.replicate k 0) st y hy1
  intro m' j hcf hnone
  have hne : m' ≠ m := fun heq => by
    subst heq
    have hpre : pad m' ++ List.replicate j.val 0 <+: [] ++ (pad m' ++ List.replicate k 0) := by
      use List.replicate (k - j.val) 0
      rw [List.nil_append, List.append_assoc, ← List.replicate_add]
      have hj : j.val + (k - j.val) = k := by omega
      rw [hj]
    have := hypre _ hpre
    simp only [Option.isNone_iff_eq_none] at hnone
    simp [hnone] at this
  have hmem : m' ∈ y.2.hQueries := hyinv.pending_in_hQueries m' j hcf hnone
  rw [hgrow.2.2.2.2] at hmem
  have hcf0 : (st.cacheF.lookup (m', j)).isSome := hinv.hQueries_in_cache m' hmem j
  have hn0 : (spongeWalk st.table (0, 0) (pad m' ++ List.replicate j.val 0)).isNone := by
    cases hw : spongeWalk st.table (0, 0) (pad m' ++ List.replicate j.val 0) with
    | none => rfl
    | some v => simp [spongeWalk_mono_of_sub hgrow.2.2.1 hyinv.table_nodup_dom hw] at hnone
  rcases List.mem_cons.mp (hpend m' j hcf0 hn0) with rfl | hrest
  · exact absurd rfl hne
  · exact hrest

open scoped Classical in
private theorem spongePhase2All_weighted {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C) (ms : List M) (st : SpongeCoupledState M R C k)
    (hc : spongeConsistent pad eval st)
    (hpend : ∀ m (j : Fin (k + 1)), (st.cacheF.lookup (m, j)).isSome →
      (spongeWalk st.table (0, 0) (pad m ++ List.replicate j.val 0)).isNone → m ∈ ms) :
    Probability.PMF.weightedSupportSum ((spongePhase2All pad k padInv ms).run st)
        (fun x => spongeConsistent pad eval x.2)
        (fun x => (Fintype.card (R × C) : ℝ≥0∞) ^ x.2.table.length) ≤
      spongeWeight pad st := by
  induction ms generalizing st with
  | nil =>
    have hp0 : spongePending pad st = 0 := by
      unfold spongePending
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro ⟨⟨m', j'⟩, _⟩ hp hnone
      exact List.not_mem_nil (hpend m' j'
        (by simp [(List.lookup_eq_some_iff_mem (List.nodup_iff_pairwise_ne.mpr
          (List.pairwise_map.mpr hc.2.1.cacheF_nodup))).mpr hp]) hnone)
    simp only [spongePhase2All, StateT.run_pure, PMF.monad_pure_eq_pure,
      Probability.PMF.weightedSupportSum_pure]
    rw [ite_eq_left_iff.mpr fun h => absurd hc h]
    simp [spongeWeight, hp0]
  | cons m ms ih =>
    simp only [spongePhase2All, StateT.run_bind, PMF.monad_bind_eq_bind]
    refine (Probability.PMF.weightedSupportSum_bind_le _ _
      (fun y : (R × C) × SpongeCoupledState M R C k => spongeConsistent pad eval y.2)
      (fun x : Unit × SpongeCoupledState M R C k => spongeConsistent pad eval x.2)
      (fun x => (Fintype.card (R × C) : ℝ≥0∞) ^ x.2.table.length)
      (fun y => spongeWeight pad y.2)
      (fun y hy1 x hx2 hxcons => by
        have hmon := spongePhase2All_mono pad k padInv ms y.2 x hx2
        have hybad : y.2.bad = false := Bool.eq_false_iff.mpr fun hb => by
          have hxb := hxcons.1
          rw [hmon.1 hb] at hxb
          exact Bool.noConfusion hxb
        have hyinv := (spongePhase2Blocks_preserves_goodInv hpad hpadInv (pref := [])
          (suf := pad m ++ List.replicate k 0) hc.1 hc.2.1 rfl hy1 hybad).1
        exact ⟨hybad, hyinv, fun e he => hxcons.2.2.1 e (hmon.2.1 e he),
          fun e he => hxcons.2.2.2 e (hmon.2.2.1 e he)⟩)
      (fun y hy1 hycons => ih y.2 hycons
        (spongePhase2All_cons_pending hpad hpadInv hc.1 hc.2.1 hpend hy1 hycons.1))).trans ?_
    exact spongePhase2Blocks_weighted hpad hpadInv eval (0, 0) (pad m ++ List.replicate k 0)
      st hc (fun s => spongeWeight pad s) fun _ _ _ => le_rfl

/-! ### Phase 1 + Phase 2 unified weighted consistency (`spongeCoupled_weighted`) -/

private theorem spongeConsistent_pullback {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (eval : PermQuery (R × C) → R × C) {padInv : List R → Option M}
    {D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)}
    {s1 st' : SpongeCoupledState M R C k} {b : Bool}
    (hmem : (b, st') ∈ (spongeCoupledFrom pad k padInv D s1).support)
    (hc' : spongeConsistent pad eval st')
    (hinv : s1.bad = false → SpongeGoodInv pad s1) :
    spongeConsistent pad eval s1 := by
  have hmon := spongeCoupled_run_mono pad k padInv D s1 st' b hmem
  have hsbad : s1.bad = false := Bool.eq_false_iff.mpr fun hb => by
    have := hc'.1
    rw [hmon.1 hb] at this
    exact Bool.noConfusion this
  exact ⟨hsbad, hinv hsbad, fun e he => hc'.2.2.1 e (hmon.2.1 e he),
    fun e he => hc'.2.2.2 e (hmon.2.2 e he)⟩

open scoped Classical in
private theorem spongeWeighted_H_step {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M}
    (eval : PermQuery (R × C) → R × C) (m : M) (st : SpongeCoupledState M R C k)
    (hc : spongeConsistent pad eval st) (wval : (Fin (k + 1) → R) → ℝ≥0∞) :
    let d0 := spongeEval (fun x => eval (.forward x)) pad k m
    Probability.PMF.weightedSupportSum (spongePhase1Handler k padInv (.inr (.inl m)) st)
        (fun y => spongeConsistent pad eval y.2 ∧ y.1 = d0)
        (fun y => wval y.1 * spongeWeight pad y.2) ≤
      wval d0 * spongeWeight pad st := by
  intro d0
  have hagree0 : ∀ j r, st.cacheF.lookup (m, j) = some r → d0 j = r := fun j r hl => by
    simpa using hc.2.2.2 _ (List.mem_of_lookup_eq_some hl)
  have hstep : spongePhase1Handler k padInv (.inr (.inl m)) st =
      (spongeFillMsg st.cacheF m).map fun d => (d, spongeStepH st m d) := rfl
  rw [hstep, Probability.PMF.weightedSupportSum_map]
  unfold Probability.PMF.weightedSupportSum
  rw [tsum_eq_single d0]
  · split_ifs with h
    · dsimp only
      rw [spongeFillMsg_apply_eq_pow_inv st.cacheF m d0 hagree0]
      unfold spongeWeight
      rw [spongePending_stepH hc.2.1 m d0, pow_add, spongeStepH]
      have hinvR : (Fintype.card R : ℝ≥0∞)⁻¹ * (Fintype.card R : ℝ≥0∞) = 1 :=
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _)
      set u := (Finset.univ.filter fun j : Fin (k + 1) => (st.cacheF.lookup (m, j)).isNone).card
      have hp : (Fintype.card R : ℝ≥0∞)⁻¹ ^ u * (Fintype.card R : ℝ≥0∞) ^ u = 1 := by
        rw [← mul_pow, hinvR, one_pow]
      refine le_of_eq ?_
      calc
        _ = wval d0 * ((Fintype.card (R × C) : ℝ≥0∞) ^ st.table.length *
              (Fintype.card R : ℝ≥0∞) ^ spongePending pad st) *
              ((Fintype.card R : ℝ≥0∞)⁻¹ ^ u * (Fintype.card R : ℝ≥0∞) ^ u) := by ring
        _ = _ := by rw [hp, mul_one]
    · simp
  · intro d hd
    simp [hd]

open scoped Classical in
private theorem spongeWeighted_inv_step {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M}
    (eval : PermQuery (R × C) → R × C) (y : R × C) (st : SpongeCoupledState M R C k)
    (hc : spongeConsistent pad eval st) (c : ℝ≥0∞)
    (wval : R × C → SpongeCoupledState M R C k → ℝ≥0∞)
    (hwval : ∀ x s', spongeConsistent pad eval s' → x = eval (.inverse y) →
      wval x s' ≤ c * spongeWeight pad s') :
    Probability.PMF.weightedSupportSum (spongePhase1Handler k padInv (.inr (.inr (.inverse y))) st)
        (fun z => spongeConsistent pad eval z.2 ∧ z.1 = eval (.inverse y))
        (fun z => wval z.1 z.2) ≤
      c * spongeWeight pad st := by
  cases hi : invLookup st.table y with
  | some x =>
    have hstep : spongePhase1Handler k padInv (.inr (.inr (.inverse y))) st = PMF.pure (x, st) := by
      simp [spongePhase1Handler, hi]
    rw [hstep, Probability.PMF.weightedSupportSum_pure]
    split_ifs with h
    · exact hwval x st h.1 h.2
    · exact zero_le
  | none =>
    have hstep : spongePhase1Handler k padInv (.inr (.inr (.inverse y))) st =
        (PMF.uniformOfFintype R).bind fun xr =>
          (PMF.uniformOfFintype C).map fun xc => ((xr, xc), spongeStepInv st (xr, xc) y) := by
      simp [spongePhase1Handler, hi]
    rw [hstep]
    refine spongeWeighted_uniformRC_single eval (eval (.inverse y)) st
      (fun x => spongeStepInv st x y) c (fun z => wval z.1 z.2)
      (fun hcons => hwval _ _ hcons rfl) fun hcons => ?_
    have hfr : ¬spongeTouchedCap st.table (eval (.inverse y)).2 := by
      rw [← spongeTouchedCapBool_eq_true_iff]
      have hxb := hcons.1
      simp only [spongeStepInv, hc.1, Bool.false_or] at hxb
      simp [hxb]
    have hp := spongePending_cons_inv hc.2.1 (y := y) hfr
      (st.bad || spongeTouchedCapBool st.table (eval (.inverse y)).2)
    unfold spongeWeight
    simp only [spongeStepInv, List.length_cons, pow_succ', hp]
    rw [← mul_assoc, ← mul_assoc, spongeCard_inv_mul_rc, one_mul]

open scoped Classical in
private theorem spongeCoupled_weighted_bind {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M}
    (eval : PermQuery (R × C) → R × C) (b : Bool) (q : ℕ ⊕ (M ⊕ PermQuery (R × C)))
    (cont : probOracleSpec (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) q →
      IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (st : SpongeCoupledState M R C k)
    (Qy : probOracleSpec (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) q ×
      SpongeCoupledState M R C k → Prop)
    {realVal : ℝ≥0∞}
    (hreal : indiffRealFixed (spongeRPConstruction pad k) eval
      (PFunctor.FreeM.bind
        (OracleComp.query (spec := probOracleSpec
          (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))) q) cont) b = realVal)
    (hback : ∀ y1 y2, (y1, y2) ∈ (spongePhase1Handler k padInv q st).support →
      ∀ x2, (b, x2) ∈ (spongeCoupledFrom pad k padInv (cont y1) y2).support →
      spongeConsistent pad eval x2 → spongeConsistent pad eval y2 ∧ Qy (y1, y2))
    (hih : ∀ y ∈ (spongePhase1Handler k padInv q st).support,
      spongeConsistent pad eval y.2 → Qy y →
      Probability.PMF.weightedSupportSum (spongeCoupledFrom pad k padInv (cont y.1) y.2)
        (fun x => x.1 = b ∧ spongeConsistent pad eval x.2)
        (fun x => (Fintype.card (R × C) : ℝ≥0∞) ^ x.2.table.length) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval (cont y.1) b * spongeWeight pad y.2)
    (hstep : Probability.PMF.weightedSupportSum (spongePhase1Handler k padInv q st)
      (fun y => spongeConsistent pad eval y.2 ∧ Qy y)
      (fun y => indiffRealFixed (spongeRPConstruction pad k) eval (cont y.1) b *
        spongeWeight pad y.2) ≤
      realVal * spongeWeight pad st) :
    Probability.PMF.weightedSupportSum ((spongePhase1Handler k padInv q st).bind fun y =>
        spongeCoupledFrom pad k padInv (cont y.1) y.2)
      (fun x => x.1 = b ∧ spongeConsistent pad eval x.2)
      (fun x => (Fintype.card (R × C) : ℝ≥0∞) ^ x.2.table.length) ≤
    indiffRealFixed (spongeRPConstruction pad k) eval
      (PFunctor.FreeM.bind
        (OracleComp.query (spec := probOracleSpec
          (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))) q) cont) b *
      spongeWeight pad st := by
  rw [hreal]
  refine (Probability.PMF.weightedSupportSum_bind_le (spongePhase1Handler k padInv q st)
    (fun y => spongeCoupledFrom pad k padInv (cont y.1) y.2)
    (fun y => spongeConsistent pad eval y.2 ∧ Qy y)
    (fun x => x.1 = b ∧ spongeConsistent pad eval x.2)
    (fun x => (Fintype.card (R × C) : ℝ≥0∞) ^ x.2.table.length)
    (fun y => indiffRealFixed (spongeRPConstruction pad k) eval (cont y.1) b *
      spongeWeight pad y.2)
    (fun ⟨y1, y2⟩ hy ⟨xb, x2⟩ hx hxcons => by
      obtain rfl : xb = b := hxcons.1
      exact hback y1 y2 hy x2 hx hxcons.2)
    (fun y hy h => hih y hy h.1 h.2)).trans hstep

private theorem spongeRealFixed_bind_inr {M R C : Type} [AddGroup R] [Zero C]
    (pad : M → List R) (k : ℕ) (eval : PermQuery (R × C) → R × C)
    {q : M ⊕ PermQuery (R × C)}
    (cont : probOracleSpec (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) (.inr q) →
      IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (b : Bool) :
    indiffRealFixed (spongeRPConstruction pad k) eval
        (PFunctor.FreeM.bind
          (OracleComp.query (spec := probOracleSpec
            (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))) (.inr q)) cont) b =
      indiffRealFixed (spongeRPConstruction pad k) eval
        (cont (match q with
          | .inl m => spongeEval (fun x => eval (.forward x)) pad k m
          | .inr p => eval p)) b := by
  rw [PFunctor.FreeM.bind_eq_bind]
  cases q with
  | inl m =>
    simp [indiffRealFixed, interpret_bind, interpret_query,
      interpret_spongeRPConstruction_pure, PMF.monad_bind_eq_bind, PMF.pure_bind]
  | inr p =>
    simp [indiffRealFixed, interpret_bind, interpret_query, PMF.monad_bind_eq_bind, PMF.pure_bind]

open scoped Classical in
private theorem spongeWeighted_unif_step {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M}
    (eval : PermQuery (R × C) → R × C) (b : Bool) (n : ℕ)
    (cont : Fin (n + 1) → IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (st : SpongeCoupledState M R C k) (hc : spongeConsistent pad eval st) :
    Probability.PMF.weightedSupportSum (spongePhase1Handler k padInv (.inl n) st)
        (fun y => spongeConsistent pad eval y.2 ∧ True)
        (fun y => indiffRealFixed (spongeRPConstruction pad k) eval (cont y.1) b *
          spongeWeight pad y.2) ≤
      ((ProbComp.unifOracle n).bind fun i =>
        indiffRealFixed (spongeRPConstruction pad k) eval (cont i)) b *
        spongeWeight pad st := by
  have hstep : spongePhase1Handler k padInv (.inl n) st =
      (ProbComp.unifOracle n).map (·, st) := by
    simp [spongePhase1Handler, StateT.lift, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.map, Function.comp_def]
  rw [hstep, Probability.PMF.weightedSupportSum_map,
    (Probability.PMF.weightedSupportSum_mono (fun _ _ _ => trivial)
      fun _ _ _ => le_rfl).antisymm
      (Probability.PMF.weightedSupportSum_mono (fun _ _ _ => ⟨hc, trivial⟩)
        fun _ _ _ => le_rfl),
    Probability.PMF.weightedSupportSum_univ_eq, PMF.bind_apply, ← ENNReal.tsum_mul_right]
  exact le_of_eq (tsum_congr fun i => by rw [mul_assoc])

open scoped Classical in
private theorem spongeCoupled_weighted_pure {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C) (a b : Bool) (st : SpongeCoupledState M R C k)
    (hc : spongeConsistent pad eval st) :
    Probability.PMF.weightedSupportSum
        (spongeCoupledFrom pad k padInv
          (pure a : ProbOracleComp
            (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) Bool)
          st)
        (fun x => x.1 = b ∧ spongeConsistent pad eval x.2)
        (fun x => (Fintype.card (R × C) : ℝ≥0∞) ^ x.2.table.length) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval
        (pure a : ProbOracleComp (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) Bool)
        b * spongeWeight pad st := by
  unfold spongeCoupledFrom indiffRealFixed
  simp only [interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind,
    Probability.PMF.weightedSupportSum_map]
  by_cases hab : b = a
  · subst hab
    rw [PMF.pure_apply_self, one_mul]
    exact (Probability.PMF.weightedSupportSum_mono (fun _ _ h => h.2)
      (fun _ _ _ => le_rfl)).trans
      (spongePhase2All_weighted hpad hpadInv eval st.hQueries st hc hc.2.1.pending_in_hQueries)
  · rw [PMF.pure_apply_of_ne _ _ hab, zero_mul]
    refine le_of_eq (tsum_eq_zero_iff.mpr fun x => ?_)
    split_ifs with h
    · exact absurd h.1.symm hab
    · exact mul_zero _

open scoped Classical in
private theorem spongeCoupled_weighted {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (hpad : IsSpongePadding pad)
    {padInv : List R → Option M} (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (hinv_ok : (∀ x y, eval (.forward x) = y ↔ x = eval (.inverse y)) ∨
      QueriesSatisfy (fun q : ℕ ⊕ (M ⊕ PermQuery (R × C)) =>
        match q with | .inr (.inr (.inverse _)) => False | _ => True) D)
    (b : Bool) (st : SpongeCoupledState M R C k) (hc : spongeConsistent pad eval st) :
    Probability.PMF.weightedSupportSum (spongeCoupledFrom pad k padInv D st)
        (fun x => x.1 = b ∧ spongeConsistent pad eval x.2)
        (fun x => (Fintype.card (R × C) : ℝ≥0∞) ^ x.2.table.length) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval D b * spongeWeight pad st := by
  induction D using OracleComp.induction generalizing st with
  | pure a => exact spongeCoupled_weighted_pure hpad hpadInv eval a b st hc
  | query_bind q cont ih =>
    have heq : spongeCoupledFrom pad k padInv
        (PFunctor.FreeM.bind
          (OracleComp.query (spec := probOracleSpec
            (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))) q) cont) st =
        (spongePhase1Handler k padInv q st).bind fun y =>
          spongeCoupledFrom pad k padInv (cont y.1) y.2 := by
      rw [PFunctor.FreeM.bind_eq_bind]
      simp only [spongeCoupledFrom, interpret_bind, interpret_query, StateT.run_bind,
        PMF.monad_bind_eq_bind, PMF.bind_bind]
      rfl
    rw [heq]
    have hih (a) (s') (hcs : spongeConsistent pad eval s') := ih a
      (hinv_ok.imp id fun h => (QueriesSatisfy.liftBind_iff.mp h).2 a) s' hcs
    have hpull : ∀ y1 y2 (hy : (y1, y2) ∈ (spongePhase1Handler k padInv q st).support)
        x2 (hx : (b, x2) ∈ (spongeCoupledFrom pad k padInv (cont y1) y2).support),
        spongeConsistent pad eval x2 → spongeConsistent pad eval y2 := fun y1 y2 hy _ hx hc' =>
      spongeConsistent_pullback eval hx hc' fun hs' =>
        spongePhase1_preserves_goodInv hpad hpadInv q st hc.1 hc.2.1 y1 y2 hy hs'
    rcases q with n | (m | (x | y))
    · refine spongeCoupled_weighted_bind eval b (.inl n) cont st (fun _ => True)
        (by
          rw [PFunctor.FreeM.bind_eq_bind]
          simp [indiffRealFixed, interpret_bind, interpret_query, PMF.monad_bind_eq_bind])
        (fun y1 y2 hy x2 hx hxcons => ⟨hpull y1 y2 hy x2 hx hxcons, trivial⟩)
        (fun y _ hy _ => hih y.1 y.2 hy) (spongeWeighted_unif_step eval b n cont st hc)
    · refine spongeCoupled_weighted_bind eval b (.inr (.inl m)) cont st
        (fun z => z.1 = spongeEval (fun x => eval (.forward x)) pad k m)
        (spongeRealFixed_bind_inr pad k eval cont b)
        (fun y1 y2 hy x2 hx hxcons => by
          refine ⟨hpull y1 y2 hy x2 hx hxcons, ?_⟩
          simp only [spongePhase1Handler] at hy
          supp_cases hy
          rename_i d hd
          funext j
          have hagree : ∀ j r, st.cacheF.lookup (m, j) = some r → d j = r := fun j r hl => by
            have h := (Probability.PMF.mem_support_pi_iff _ _).mp hd j
            simp only [hl, PMF.mem_support_pure_iff] at h
            exact h
          exact (by simpa using hxcons.2.2.2 _ ((spongeCoupled_run_mono pad k padInv _ _ x2 b
            hx).2.2 _ (List.mem_of_lookup_eq_some ((spongeInsertMissing_lookup m d st.cacheF
            hagree).1 j))) : _ = d j).symm)
        (fun y _ hy _ => hih y.1 y.2 hy)
        (spongeWeighted_H_step eval m st hc fun d =>
          indiffRealFixed (spongeRPConstruction pad k) eval (cont d) b)
    · refine spongeCoupled_weighted_bind eval b (.inr (.inr (.forward x))) cont st
        (fun z => z.1 = eval (.forward x)) (spongeRealFixed_bind_inr pad k eval cont b)
        (fun y1 y2 hy x2 hx hxcons =>
          ⟨hpull y1 y2 hy x2 hx hxcons,
            (hxcons.2.2.1 _ ((spongeCoupled_run_mono pad k padInv _ _ x2 b hx).2.1 _
              (spongeFwdStep_grow k padInv x st (y1, y2) hy).2.2.2.1)).symm⟩)
        (fun y _ hy _ => hih y.1 y.2 hy)
        (spongeFwdStep_weighted hpad hpadInv eval x st hc _ _ fun y _ _ hy1 => by rw [hy1])
    · rcases hinv_ok with hbij | hnoinv
      · refine spongeCoupled_weighted_bind eval b (.inr (.inr (.inverse y))) cont st
          (fun z => z.1 = eval (.inverse y)) (spongeRealFixed_bind_inr pad k eval cont b)
          (fun y1 y2 hy x2 hx hxcons => by
            refine ⟨hpull y1 y2 hy x2 hx hxcons, ?_⟩
            unfold spongePhase1Handler at hy
            cases hi : invLookup st.table y <;> simp only [hi] at hy
            · supp_cases hy
              exact (hbij _ y).mp (hxcons.2.2.1 _ ((spongeCoupled_run_mono pad k padInv _ _ x2 b
                hx).2.1 _ List.mem_cons_self))
            · supp_cases hy
              exact (hbij _ y).mp (hc.2.2.1 _ (mem_of_invLookup_eq_some hi)))
          (fun z _ hz _ => hih z.1 z.2 hz)
          (spongeWeighted_inv_step eval y st hc _
            (fun a s' => indiffRealFixed (spongeRPConstruction pad k) eval (cont a) b *
              spongeWeight pad s')
            fun x s' _ hx => by rw [hx])
      · exact absurd (QueriesSatisfy.liftBind_iff.mp hnoinv).1 False.elim

end SpongeWeighted

/-! ### Sponge RF and Sponge RP Indifferentiability -/

open scoped Classical in
private theorem one_le_card_pow_mul_extPerms {α : Type} [Fintype α] [DecidableEq α]
    (T : List (α × α)) (hdom : T.Pairwise (fun a b => a.1 ≠ b.1))
    (hrng : T.Pairwise (fun a b => a.2 ≠ b.2)) :
    1 ≤ (Fintype.card α : ℝ≥0∞) ^ T.length *
      (PMF.uniformOfFintype (Equiv.Perm α)).toOuterMeasure {π | AgreesWith T π} := by
  have hcard : Fintype.card (Equiv.Perm α) ≤ Fintype.card α ^ T.length * (extPerms T).card := by
    induction T with
    | nil => simp
    | cons p T ih =>
      rcases List.pairwise_cons.mp hdom with ⟨hdx, hdom'⟩
      rcases List.pairwise_cons.mp hrng with ⟨hry, hrng'⟩
      have hx : T.lookup p.1 = none :=
        List.lookup_eq_none_iff.mpr fun q hq => bne_iff_ne.mpr (hdx q hq)
      have hy : p.2 ∈ unusedRange T :=
        mem_unusedRange_iff.mpr (invLookup_eq_none_iff.mpr fun q hq => (hry q hq).symm)
      have hrec := card_extPerms_eq_card_unusedRange_mul hx hy
      have hu : (unusedRange T).card ≤ Fintype.card α := Finset.card_le_univ _
      calc
        Fintype.card (Equiv.Perm α)
            ≤ Fintype.card α ^ T.length * (extPerms T).card := ih hdom' hrng'
        _ = Fintype.card α ^ T.length * ((unusedRange T).card * (extPerms (p :: T)).card) := by
            rw [hrec]
        _ ≤ Fintype.card α ^ T.length * (Fintype.card α * (extPerms (p :: T)).card) := by gcongr
        _ = Fintype.card α ^ (p :: T).length * (extPerms (p :: T)).card := by
            simp only [List.length_cons, pow_succ']
            ring
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype]
  have heq : (Finset.univ.filter (· ∈ {π : Equiv.Perm α | AgreesWith T π})).card =
      (extPerms T).card := by
    refine congrArg Finset.card (Finset.ext fun π => ?_)
    simp [mem_extPerms_iff]
  rw [heq]
  calc
    (1 : ℝ≥0∞)
        = (Fintype.card (Equiv.Perm α) : ℝ≥0∞) * (Fintype.card (Equiv.Perm α) : ℝ≥0∞)⁻¹ :=
          (ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
            (ENNReal.natCast_ne_top _)).symm
    _ ≤ ((Fintype.card α : ℝ≥0∞) ^ T.length * ((extPerms T).card : ℝ≥0∞)) *
          (Fintype.card (Equiv.Perm α) : ℝ≥0∞)⁻¹ := by
          gcongr
          exact_mod_cast hcard
    _ = (Fintype.card α : ℝ≥0∞) ^ T.length *
          ((extPerms T).card * (Fintype.card (Equiv.Perm α) : ℝ≥0∞)⁻¹) := by
          rw [mul_assoc]

open scoped Classical in
private theorem spongeCoupledRun_good_sum_le {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} {padInv : List R → Option M}
    (eval : PermQuery (R × C) → R × C)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (bad agrees : SpongeCoupledState M R C k → Prop) {b' : Bool} {realP : ℝ≥0∞}
    (hbad : ∀ s, ¬bad s → s.bad = false)
    (hcons : ∀ s, (b', s) ∈ (spongeCoupledRun pad k padInv D).support →
      s.bad = false → agrees s → spongeConsistent pad eval s)
    (hw : Probability.PMF.weightedSupportSum (spongeCoupledRun pad k padInv D)
        (fun x => x.1 = b' ∧ spongeConsistent pad eval x.2)
        (fun x => (Fintype.card (R × C) : ℝ≥0∞) ^ x.2.table.length) ≤
      realP) :
    (∑' s : SpongeCoupledState M R C k,
        if ¬bad s ∧ agrees s then
          spongeCoupledRun pad k padInv D (b', s) *
            (Fintype.card (R × C) : ℝ≥0∞) ^ s.table.length
        else 0) ≤
      realP := by
  refine le_trans ?_ hw
  unfold Probability.PMF.weightedSupportSum
  rw [tsum_prod', tsum_eq_single b']
  · refine tsum_le_tsum fun s => ?_
    by_cases hsupp : (b', s) ∈ (spongeCoupledRun pad k padInv D).support
    · split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨rfl, hcons s hsupp (hbad s h1.1) h1.2⟩ h2
      · exact zero_le
      · exact zero_le
    · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp]
      simp
  · intro c hc
    exact tsum_eq_zero_iff.mpr fun s => by simp [hc]

private theorem spongeAdvantage_le_of_good_le {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {k : ℕ} {pad : M → List R} (padInv : List R → Option M)
    {pReal pIdeal : PMF Bool}
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) {Q : ℕ}
    (hQ : D.CostBounded (spongeRPCost pad k) Q)
    (hmarg : (spongeCoupledRun pad k padInv D).map Prod.fst = pIdeal)
    (hdom : ∀ b : Bool,
      (spongeCoupledRun pad k padInv D).toOuterMeasure {x | x.1 = b ∧ ¬(x.2.bad = true)} ≤
        pReal b) :
    |(pReal true).toReal - (pIdeal true).toReal| ≤ (Q : ℝ) ^ 2 / Fintype.card C := by
  have hdiff := Probability.PMF.abs_sub_le_of_good_le pReal pIdeal
    (spongeCoupledRun pad k padInv D) (fun s => s.bad = true) hmarg hdom
  have hbad := spongeCoupledRun_bad_le pad k padInv hQ
  have hC : (Fintype.card C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ennreal_to_real at hbad
  push_cast at hbad
  rw [← div_eq_mul_inv] at hbad
  exact hdiff.trans hbad

private def spongeLiftRF {M R C : Type} {k : ℕ}
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)) :
    ProbOracleComp (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) Bool :=
  interpret (fun q : ℕ ⊕ (M ⊕ (R × C)) =>
    match q with
    | .inl n => query (spec := probOracleSpec
        (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))) (.inl n)
    | .inr (.inl m) => query (spec := probOracleSpec
        (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))) (.inr (.inl m))
    | .inr (.inr x) => query (spec := probOracleSpec
        (IndiffSpec M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)))
        (.inr (.inr (.forward x)))) D

private theorem spongeLiftRF_no_inverse {M R C : Type} {k : ℕ}
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)) :
    QueriesSatisfy
      (fun q : ℕ ⊕ (M ⊕ PermQuery (R × C)) =>
        match q with | .inr (.inr (.inverse _)) => False | _ => True)
      (spongeLiftRF D) := by
  induction D using OracleComp.induction with
  | pure a =>
    rw [spongeLiftRF, interpret_pure]
    exact QueriesSatisfy.pure _
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, spongeLiftRF, interpret_bind, interpret_query]
    rcases q with n | (m | x) <;>
      exact QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun a => by simpa [spongeLiftRF] using ih a⟩

private theorem costBounded_spongeLiftRF {M R C : Type} {pad : M → List R} {k Q : ℕ}
    {D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)}
    (hQ : D.CostBounded (spongeRFCost pad k) Q) :
    IndiffDistinguisher.CostBounded (spongeRPCost pad k) (spongeLiftRF D) Q := by
  induction hQ with
  | pure a n =>
    rw [spongeLiftRF, interpret_pure]
    exact IsCostBounded.pure a n
  | liftBind q cont n _ ih =>
    rw [spongeLiftRF, interpret_bind, interpret_query]
    rcases q with r | (m | x)
    · exact IsCostBounded.liftBind (Sum.inl r) _ n ih
    · exact IsCostBounded.liftBind (Sum.inr (Sum.inl m)) _ n ih
    · exact IsCostBounded.liftBind (Sum.inr (Sum.inr (PermQuery.forward x))) _ n ih

private theorem indiffRealFixed_spongeLiftRF {M R C : Type} [AddGroup R] [Zero C]
    (pad : M → List R) (k : ℕ) (f : R × C → R × C) (eval : PermQuery (R × C) → R × C)
    (heval : ∀ x, eval (.forward x) = f x)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)) :
    indiffRealFixed (spongeRPConstruction pad k) eval (spongeLiftRF D) =
      indiffRealFixed (spongeRFConstruction pad k) f D := by
  unfold indiffRealFixed spongeLiftRF
  rw [interpret_interpret]
  congr 1
  funext q
  rcases q with n | (m | x)
  · simp [sumHandler]
  · simp only [interpret_query]
    dsimp only [sumHandler]
    rw [interpret_spongeRPConstruction_pure, interpret_spongeRFConstruction_pure]
    have hf : (fun x => eval (.forward x)) = f := funext heval
    rw [hf]
  · simp only [interpret_query]
    dsimp only [sumHandler]
    rw [heval]

private theorem indiffIdealGame_simSpongeRF_eq_simSpongeRP_liftRF {M R C : Type}
    [DecidableEq M] [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (k : ℕ) (padInv : List R → Option M)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)) :
    indiffIdealGame (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRF k padInv) D =
      indiffIdealGame (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv)
        (spongeLiftRF D) := by
  unfold indiffIdealGame spongeLiftRF
  congr 1
  funext f₀
  rw [interpret_interpret]
  congr 1
  congr 1
  congr 1
  funext q
  rcases q with n | (m | x) <;>
    exact by
      dsimp only
      rw [interpret_query]
      rfl

open scoped Classical in
private theorem spongeCoupled_weighted_init {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    {pad : M → List R} (hpad : IsSpongePadding pad) {k : ℕ}
    (padInv : List R → Option M) (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (eval : PermQuery (R × C) → R × C)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C))
    (heval : (∀ x y, eval (.forward x) = y ↔ x = eval (.inverse y)) ∨
      QueriesSatisfy
        (fun q : ℕ ⊕ (M ⊕ PermQuery (R × C)) =>
          match q with | .inr (.inr (.inverse _)) => False | _ => True) D)
    (bad agrees : SpongeCoupledState M R C k → Prop)
    (hbad : ∀ s, ¬bad s → s.bad = false) (b' : Bool)
    (hcons : ∀ s, (b', s) ∈ (spongeCoupledRun pad k padInv D).support →
      s.bad = false → agrees s → spongeConsistent pad eval s) :
    (∑' s : SpongeCoupledState M R C k,
        if ¬bad s ∧ agrees s then
          (spongeCoupledRun pad k padInv D) (b', s) *
            (Fintype.card (R × C) : ℝ≥0∞) ^ s.table.length
        else 0) ≤
      indiffRealFixed (spongeRPConstruction pad k) eval D b' := by
  have hc0 : spongeConsistent pad eval (spongeCoupledInit (k := k)) :=
    ⟨rfl, spongeGoodInv_init pad hpad, fun _ h => by simp [spongeCoupledInit] at h,
      fun _ h => by simp [spongeCoupledInit] at h⟩
  have hw := spongeCoupled_weighted hpad hpadInv eval D heval b' spongeCoupledInit hc0
  have hw0 : spongeWeight pad (spongeCoupledInit (M := M) (R := R) (C := C) (k := k)) = 1 := by
    simp [spongeWeight, spongeCoupledInit, spongePending]
  rw [hw0, mul_one] at hw
  exact spongeCoupledRun_good_sum_le eval D bad agrees hbad hcons hw

open scoped Classical in
/-- Fixed-output-length random-transformation sponge indifferentiability upper bound
(unregistered step after [BertoniDaemenPeetersVanAssche2008], `#5293`): the fixed-output (`k + 1`
rate blocks) sponge construction over a random transformation `f : R × C → R × C` with any
non-empty injective last-nonzero padding `pad` (not required to be prefix-free) is indifferentiable
from a random oracle `M → (Fin (k + 1) → R)` via `simSpongeRF`, with advantage at most `Q² / |C|`
for primitive-call budget `Q`. This is an information-theoretic query-bounded result with no
computational runtime assumption on `D` or `padInv`. -/
theorem spongeRF_indifferentiable {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (hpad : IsSpongePadding pad) (k : ℕ)
    (padInv : List R → Option M) (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (R × C) (R × C)) (Q : ℕ)
    (hQ : D.CostBounded (spongeRFCost pad k) Q) :
    indiffAdvantage (spongeRFConstruction pad k) (indiffEagerUniformFunc (R × C) (R × C))
      (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRF k padInv) D ≤
      (Q : ℝ) ^ 2 / Fintype.card C := by
  unfold indiffAdvantage
  rw [indiffEagerUniformFunc, indiffRealGame_eagerOracle,
    indiffIdealGame_simSpongeRF_eq_simSpongeRP_liftRF]
  let evalF : (R × C → R × C) → PermQuery (R × C) → R × C := fun f q =>
    match q with | .forward x => f x | .inverse _ => (0, 0)
  have hdom (b : Bool) :
      (spongeCoupledRun pad k padInv (spongeLiftRF D)).toOuterMeasure
          {x | x.1 = b ∧ ¬(x.2.bad = true)} ≤
        ((PMF.uniformOfFintype (R × C → R × C)).bind
          (fun f => indiffRealFixed (spongeRFConstruction pad k) f D)) b := by
    refine Probability.PMF.toOuterMeasure_good_le_of_weighted
      (PMF.uniformOfFintype (R × C → R × C))
      (fun f => indiffRealFixed (spongeRFConstruction pad k) f D)
      (spongeCoupledRun pad k padInv (spongeLiftRF D)) (fun s => s.bad = true)
      (fun f s => ∀ p ∈ s.table, f p.1 = p.2)
      (fun s => (Fintype.card (R × C) : ℝ≥0∞) ^ s.table.length) b ?_ ?_
    · intro s hsupp hgood
      have hinv := (spongeCoupledRun_good_inv_and_done hpad hpadInv (spongeLiftRF D) hsupp
        (Bool.eq_false_iff.mpr hgood)).1
      rw [Probability.PMF.toOuterMeasure_uniformOfFintype_forall_mem s.table hinv.table_nodup_dom,
        ENNReal.mul_inv_cancel (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
          (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))]
    · intro f
      rw [← indiffRealFixed_spongeLiftRF pad k f (evalF f) (fun _ => rfl) D]
      exact spongeCoupled_weighted_init hpad padInv hpadInv (evalF f) (spongeLiftRF D)
        (Or.inr (spongeLiftRF_no_inverse D)) (fun s => s.bad = true)
        (fun s => ∀ p ∈ s.table, f p.1 = p.2) (fun _ => Bool.eq_false_iff.mpr) b
        fun s hsupp hgood hagr =>
          (spongeCoupledRun_good_inv_and_done hpad hpadInv (spongeLiftRF D) hsupp hgood).2
            (evalF f) hagr
  exact spongeAdvantage_le_of_good_le padInv (spongeLiftRF D) (costBounded_spongeLiftRF hQ)
    (spongeCoupledRun_map_fst pad k padInv (spongeLiftRF D)) hdom

open scoped Classical in
private theorem spongeRP_indifferentiable_sharp {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (hpad : IsSpongePadding pad) (k : ℕ)
    (padInv : List R → Option M) (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) (Q : ℕ)
    (hQ : D.CostBounded (spongeRPCost pad k) Q) :
    indiffAdvantage (spongeRPConstruction pad k) (indiffEagerUniformPerm (R × C))
      (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv) D ≤
      (Q : ℝ) ^ 2 / Fintype.card C := by
  unfold indiffAdvantage
  rw [indiffEagerUniformPerm, indiffRealGame_eagerOracle]
  have hdom (b : Bool) :
      (spongeCoupledRun pad k padInv D).toOuterMeasure {x | x.1 = b ∧ ¬(x.2.bad = true)} ≤
        ((PMF.uniformOfFintype (Equiv.Perm (R × C))).bind
          (fun π => indiffRealFixed (spongeRPConstruction pad k) (evalPerm π) D)) b := by
    refine Probability.PMF.toOuterMeasure_good_le_of_weighted
      (PMF.uniformOfFintype (Equiv.Perm (R × C)))
      (fun π => indiffRealFixed (spongeRPConstruction pad k) (evalPerm π) D)
      (spongeCoupledRun pad k padInv D) (fun s => s.bad = true)
      (fun π s => RandomPermutation.AgreesWith s.table π)
      (fun s => (Fintype.card (R × C) : ℝ≥0∞) ^ s.table.length) b ?_ ?_
    · intro s hsupp hgood
      have hinv := (spongeCoupledRun_good_inv_and_done hpad hpadInv D hsupp
        (Bool.eq_false_iff.mpr hgood)).1
      exact one_le_card_pow_mul_extPerms s.table hinv.table_nodup_dom hinv.table_nodup_rng
    · intro π
      exact spongeCoupled_weighted_init hpad padInv hpadInv (evalPerm π) D
        (Or.inl fun x y => π.eq_symm_apply.symm) (fun s => s.bad = true)
        (RandomPermutation.AgreesWith ·.table π) (fun _ => Bool.eq_false_iff.mpr) b
        fun s hsupp hgood hagr =>
          (spongeCoupledRun_good_inv_and_done hpad hpadInv D hsupp hgood).2 (evalPerm π) hagr
  exact spongeAdvantage_le_of_good_le padInv D hQ (spongeCoupledRun_map_fst pad k padInv D) hdom

/-- Fixed-output-length random-permutation sponge indifferentiability upper bound
(unregistered step after [BertoniDaemenPeetersVanAssche2008], `#5293`): the fixed-output (`k + 1`
rate blocks) sponge construction over an invertible random permutation `(P, P⁻¹)` on `R × C` with
any non-empty injective last-nonzero padding `pad` is indifferentiable from a random oracle
`M → (Fin (k + 1) → R)` via `simSpongeRP`, with advantage at most
`Q² / |C| + Q (Q - 1) / (2 |R| |C|)` for total query budget `Q`. -/
theorem spongeRP_indifferentiable {M R C : Type} [DecidableEq M]
    [AddGroup R] [Fintype R] [Nonempty R] [DecidableEq R]
    [Zero C] [Fintype C] [Nonempty C] [DecidableEq C]
    (pad : M → List R) (hpad : IsSpongePadding pad) (k : ℕ)
    (padInv : List R → Option M) (hpadInv : ∀ blks m, padInv blks = some m ↔ pad m = blks)
    (D : IndiffDistinguisher M (Fin (k + 1) → R) (PermQuery (R × C)) (R × C)) (Q : ℕ)
    (hQ : D.CostBounded (spongeRPCost pad k) Q) :
    indiffAdvantage (spongeRPConstruction pad k) (indiffEagerUniformPerm (R × C))
      (indiffLazyUniformRO M (Fin (k + 1) → R)) (simSpongeRP k padInv) D ≤
      (Q : ℝ) ^ 2 / Fintype.card C +
        (Q : ℝ) * ((Q : ℝ) - 1) / (2 * Fintype.card R * Fintype.card C) := by
  have hsharp := spongeRP_indifferentiable_sharp pad hpad k padInv hpadInv D Q hQ
  have hnonneg : (0 : ℝ) ≤ (Q : ℝ) * ((Q : ℝ) - 1) / (2 * Fintype.card R * Fintype.card C) := by
    refine div_nonneg ?_ (by positivity)
    cases Q with
    | zero => simp
    | succ q =>
      have h1 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have h2 : ((q + 1 : ℕ) : ℝ) - 1 = (q : ℝ) := by
        push_cast
        ring
      rw [h2]
      positivity
  linarith

/-! ### Instantiation with `pad10star` (non-prefix-free standard sponge padding) -/

/-- Fixed-output-length random-transformation sponge indifferentiability upper bound instantiated
with `Cslib.BitString.pad10star` (unregistered step after [BertoniDaemenPeetersVanAssche2008],
`#5293`): the fixed-output (`k + 1` rate blocks) sponge over a random transformation on
`BitString r × BitString c` with `r > 0` has indifferentiability advantage at most `Q² / 2^c`. -/
theorem spongeRF_pad10star_indifferentiable {r c : ℕ} (hr : 0 < r) (k : ℕ)
    (D : IndiffDistinguisher (List Bool) (Fin (k + 1) → BitString r)
      (BitString r × BitString c) (BitString r × BitString c)) (Q : ℕ)
    (hQ : D.CostBounded (spongeRFCost (spongePad10Star r) k) Q) :
    indiffAdvantage (spongeRFConstruction (spongePad10Star r) k)
      (indiffEagerUniformFunc (BitString r × BitString c) (BitString r × BitString c))
      (indiffLazyUniformRO (List Bool) (Fin (k + 1) → BitString r))
      (simSpongeRF k (spongeUnpad10Star r)) D ≤
      (Q : ℝ) ^ 2 / Fintype.card (BitString c) :=
  spongeRF_indifferentiable (spongePad10Star r) (isSpongePadding_pad10star hr) k
    (spongeUnpad10Star r) (spongeUnpad10Star_eq_some_iff hr) D Q hQ

/-- Fixed-output-length random-permutation sponge indifferentiability upper bound instantiated with
`Cslib.BitString.pad10star` (unregistered step after [BertoniDaemenPeetersVanAssche2008], `#5293`):
the fixed-output (`k + 1` rate blocks) sponge over an invertible random permutation `(P, P⁻¹)` on
`BitString r × BitString c` with `r > 0` has indifferentiability advantage at most
`Q² / 2^c + Q (Q - 1) / (2 · 2^r · 2^c)`. -/
theorem spongeRP_pad10star_indifferentiable {r c : ℕ} (hr : 0 < r) (k : ℕ)
    (D : IndiffDistinguisher (List Bool) (Fin (k + 1) → BitString r)
      (PermQuery (BitString r × BitString c)) (BitString r × BitString c)) (Q : ℕ)
    (hQ : D.CostBounded (spongeRPCost (spongePad10Star r) k) Q) :
    indiffAdvantage (spongeRPConstruction (spongePad10Star r) k)
      (indiffEagerUniformPerm (BitString r × BitString c))
      (indiffLazyUniformRO (List Bool) (Fin (k + 1) → BitString r))
      (simSpongeRP k (spongeUnpad10Star r)) D ≤
      (Q : ℝ) ^ 2 / Fintype.card (BitString c) +
        (Q : ℝ) * ((Q : ℝ) - 1) /
          (2 * Fintype.card (BitString r) * Fintype.card (BitString c)) :=
  spongeRP_indifferentiable (spongePad10Star r) (isSpongePadding_pad10star hr) k
    (spongeUnpad10Star r) (spongeUnpad10Star_eq_some_iff hr) D Q hQ

end Cslib.Crypto
