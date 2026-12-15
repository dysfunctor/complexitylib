/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.LampChart.Coding
public import CslibFrontier.Probability.MarkovChain.LampPlacementRate
public import CslibFrontier.Foundations.Geometry.CAT0.LampCertificate
public import CslibFrontier.Foundations.Geometry.CAT0.Ultralimit

/-!
# The placement of the lamp graph

**[OpenAI2026HamiltonianPermanent, proof of Lemma 7.2, "The lamp graph and its placement"].**
The entropy rate of the lamp arrays along the padded physical walk of any edge law `α` on the
lamp graph is at most `C₀ (1 + E_α)` per step, with `C₀ = (C + 1)/2 + 1` for the description
constant `C` (`Cslib.Probability.LampChart.blockEntropy_padded_le`): this is the coding hypothesis
of [OpenAI2026HamiltonianPermanent, Lemma 7.3] in its entropy-rate form
(`Cslib.Probability.MarkovChain.Lamp.exists_lampPlacement_of_rate`).

## Main results

* `Cslib.Probability.LampChart.blockEntropy_padded_le`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, proof of Lemma 7.2
  ][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Real Cslib.Probability.PMF Cslib.Probability.MarkovChain
  Cslib.Probability.MarkovChain.Padded Cslib.Probability.MarkovChain.Lamp

namespace Cslib.Probability.LampChart

variable {n : ℕ} [NeZero n] {r : ℕ → ℕ} {ι : Type} [Fintype ι] {P M : ℕ}
  (σ : ∀ a, Batch n r a → Batch n r (a + 1)) (rep : ∀ a, ι → Batch n r a → Fin (r a) → Bool)
  (typ : ∀ a, ι → (Fin (r a) → Bool) → Prop) {cf cb cS cl C : ℝ}

/-- **The coding hypothesis of Lemma 7.3 for the lamp graph**: along the padded physical walk of
a symmetric edge law `α`, the lamp arrays have entropy rate at most `C₀ (1 + E_α)` with
`C₀ = (C + 1)/2 + 1`. -/
theorem blockEntropy_padded_le (hcf : 1 ≤ cf) (hC : 0 ≤ C)
    (hb : ∀ a : Fin P, 3 + logb 2 P + logb 2 (Fintype.card ι) + r a ≤ C * cb)
    (hF : 3 + P * logb 2 (Fintype.card ι) + nbits r P ≤ C * cS)
    (hL : 4 + logb 2 M + 4 * (2 : ℝ) ^ (-cf) * nbits r P + logb 2 (Fintype.card (Batch n r 0)) ≤
      C * cS)
    (hl : ∀ (θ : Fin P → ι) (h : Reports r P), Typical typ θ h →
      5 + logb 2 M + 4 * (2 : ℝ) ^ (-cf) * nbits r P + logb 2 (list σ rep θ h).card ≤ C * cl)
    (hcost : ∀ u v : State n r ι P M, Adj u v → 0 ≤ cost σ rep typ cf cb cS cl u v)
    {G : Type} [Fintype G] [Nonempty G] (ref' : G → State n r ι P M)
    (α : PMF (State n r ι P M × State n r ι P M)) (hαs : ∀ u v, α (u, v) = α (v, u))
    (hαadj : ∀ u v, α (u, v) ≠ 0 → Adj u v) (m : ℕ) :
    blockEntropy ((pad α (referencePairs ref')).map Prod.fst)
      (conditionalSnd (pad α (referencePairs ref'))) State.lamps m ≤
      ((C + 1) / 2 + 1) * (1 + ∑ p, (α p).toReal * cost σ rep typ cf cb cS cl p.1 p.2) * m +
        logb 2 (Fintype.card (State n r ι P M)) := by
  classical
  let ν := referencePairs ref'
  let μ := pad α ν
  let c := cost (P := P) (M := M) σ rep typ cf cb cS cl
  let t (u v : State n r ι P M) := if u = v then 0 else c u v
  have hK := bind_conditionalSnd_of_symm μ (pad_symm α ν hαs)
  have hKadj : ∀ u v, (μ.map Prod.fst) u ≠ 0 → conditionalSnd μ u v ≠ 0 → u = v ∨ Adj u v := by
    intro u v hu hv
    by_cases huv : u = v
    · exact Or.inl huv
    right
    have h1 : μ (u, v) ≠ 0 := by
      rw [← marginal_mul_conditionalSnd]
      exact mul_ne_zero hu hv
    refine hαadj u v fun h0 => h1 ?_
    simp [μ, pad, h0, PMF.map_apply, Ne.symm huv]
  have h := blockEntropy_lamps_le σ rep typ hcf hC hb hF hL hl (μ.map Prod.fst)
    (conditionalSnd μ) hK hKadj m
  let E := ∑ p, (α p).toReal * c p.1 p.2
  have hE : 0 ≤ E := Finset.sum_nonneg fun p _ => by
    by_cases h0 : α p = 0
    · simp [h0]
    · exact mul_nonneg ENNReal.toReal_nonneg (hcost _ _ (hαadj _ _ h0))
  have hX : ∑ u, ((μ.map Prod.fst) u).toReal * ∑ v, (conditionalSnd μ u v).toReal *
      t u v = E / 2 := by
    simp only [Finset.mul_sum, ← mul_assoc, ← ENNReal.toReal_mul, marginal_mul_conditionalSnd]
    rw [← Fintype.sum_prod_type (fun p => (μ p).toReal * t p.1 p.2)]
    rw [sum_pad_mul α ν t (by simp [t])]
    unfold E
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h0 : α p = 0
    · simp [h0]
    · simp only [t, ite_eq_right (hαadj _ _ h0).1]
  dsimp only [t, c] at hX
  rw [hX] at h
  refine h.trans ?_
  change _ + _ ≤ _ * (1 + E) * m + _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg hE hm, mul_nonneg hC hm]

/-! ### The class of spaces -/

/-- A member of a class of Hadamard spaces: a nonempty space in it. -/
structure Member (M : CAT0.HadamardClass) where
  /-- The space. -/
  Y : Type
  [inst : MetricSpace Y]
  mem : M.Mem Y
  ne : Nonempty Y

attribute [instance] Member.inst

/-- **The class of [OpenAI2026HamiltonianPermanent, Section 7]**: Hadamard spaces closed under
positive rescaling, closed convex subsets, pointed ultralimits and finite `ℓ²` products, with a
nonempty member and without ports. -/
structure LampClass extends CAT0.ProductClass where
  nonempty : Nonempty (Member toHadamardClass)
  noPorts : ¬RotationMap.HasPorts fun i : Member toHadamardClass => i.Y

namespace LampClass

variable (M : LampClass)

instance (i : Member M.toHadamardClass) : CompleteCAT0Space i.Y := M.cat0 i.Y i.mem

/-- The members of the class can be rescaled. -/
theorem scale (i : Member M.toHadamardClass) (c : ℝ) (hc : 0 < c) :
    ∃ j : Member M.toHadamardClass, ∃ e : i.Y → j.Y, ∀ a b, dist (e a) (e b) = c * dist a b := by
  have : Fact (0 < c) := ⟨hc⟩
  exact ⟨⟨CAT0.Rescaled c i.Y, M.rescale i.Y c i.mem, ⟨CAT0.Rescaled.of i.ne.some⟩⟩,
    CAT0.Rescaled.of, fun a b => CAT0.Rescaled.dist_of a b⟩

/-- The two factors of a binary product. -/
@[expose] def binY (i j : Member M.toHadamardClass) : Bool → Type := fun b => Bool.rec j.Y i.Y b

instance binInst (i j : Member M.toHadamardClass) (b : Bool) : MetricSpace (binY M i j b) :=
  Bool.rec (motive := fun b => MetricSpace (binY M i j b)) j.inst i.inst b

theorem binY_mem (i j : Member M.toHadamardClass) (b : Bool) : M.Mem (binY M i j b) := by
  cases b
  · exact j.mem
  · exact i.mem

/-- The binary `ℓ²` product of two members is (a copy of) a member. -/
theorem prod (i j : Member M.toHadamardClass) :
    ∃ k : Member M.toHadamardClass, ∃ e : i.Y × j.Y → k.Y,
      ∀ p q, dist (e p) (e q) ^ 2 = dist p.1 q.1 ^ 2 + dist p.2 q.2 ^ 2 := by
  let e : i.Y × j.Y → PiLp 2 (binY M i j) := fun p =>
    WithLp.toLp 2 fun b => Bool.rec (motive := fun b => binY M i j b) p.2 p.1 b
  refine ⟨⟨PiLp 2 (binY M i j), M.pi Bool (binY M i j) (binY_mem M i j),
    ⟨e (i.ne.some, j.ne.some)⟩⟩, e, fun p q => ?_⟩
  rw [PiLp.dist_sq_eq_sum, Fintype.sum_bool]
  rfl

/-- **The placement of the lamp graph** [OpenAI2026HamiltonianPermanent, Lemma 7.3 applied in
the proof of Lemma 7.2]: some member carries a placement of the states with every squared edge
length at most its cost, and the reference states of independent uniform arrays far apart. -/
theorem exists_lamp_placement {n : ℕ} [NeZero n] {r : ℕ → ℕ} {ι : Type} [Fintype ι]
    {P Ml : ℕ} (σ : ∀ a, Batch n r a → Batch n r (a + 1))
    (rep : ∀ a, ι → Batch n r a → Fin (r a) → Bool) (typ : ∀ a, ι → (Fin (r a) → Bool) → Prop)
    {cf cb cS cl C : ℝ} (hcf : 1 ≤ cf) (hfb : cf ≤ cb) (hbS : cb ≤ cS) (h1l : 1 ≤ cl)
    (hlS : cl ≤ cS) (hC : 0 ≤ C)
    (hb : ∀ a : Fin P, 3 + logb 2 P + logb 2 (Fintype.card ι) + r a ≤ C * cb)
    (hF : 3 + P * logb 2 (Fintype.card ι) + nbits r P ≤ C * cS)
    (hL : 4 + logb 2 Ml + 4 * (2 : ℝ) ^ (-cf) * nbits r P +
      logb 2 (Fintype.card (Batch n r 0)) ≤ C * cS)
    (hl : ∀ (θ : Fin P → ι) (h : Reports r P), Typical typ θ h →
      5 + logb 2 Ml + 4 * (2 : ℝ) ^ (-cf) * nbits r P + logb 2 (list σ rep θ h).card ≤ C * cl)
    (θ₀ : Fin P → ι)
    (hN : 48 * 10 ^ 13 * (1 + 2 * ((C + 1) / 2 + 1)) * cS ≤
      logb 2 (Fintype.card (Fin Ml → Batch n r 0))) :
    ∃ (i : Member M.toHadamardClass) (z : State n r ι P Ml → i.Y),
      (∀ u v, Adj u v → dist (z u) (z v) ^ 2 ≤ cost σ rep typ cf cb cS cl u v) ∧
      logb 2 (Fintype.card (Fin Ml → Batch n r 0)) / (16 * 10 ^ 13 * (1 + 2 * ((C + 1) / 2 + 1))) *
          (Fintype.card (Fin Ml → Batch n r 0) : ℝ) ^ 2 ≤
        ∑ g, ∑ g', dist (z (ref θ₀ g)) (z (ref θ₀ g')) ^ 2 := by
  have : Nonempty (Member M.toHadamardClass) := M.nonempty
  have hne : ∀ i : Member M.toHadamardClass, Nonempty i.Y := fun i => i.ne
  have hedge : 1 < Fintype.card (Fin Ml → Batch n r 0) →
      ∃ u v : State n r ι P Ml, Adj u v := by
    intro hcard
    obtain ⟨g, g', hg⟩ := Fintype.one_lt_card_iff.mp hcard
    obtain heq | ⟨w, _, hw⟩ := (reflTransGen_adj (ref θ₀ g) (ref θ₀ g')).cases_tail
    · exact (hg (congrArg State.lamps heq.symm)).elim
    · exact ⟨_, _, hw⟩
  have hcost : ∀ u v : State n r ι P Ml, Adj u v → 1 ≤ cost σ rep typ cf cb cS cl u v ∧
      cost σ rep typ cf cb cS cl u v ≤ cS := fun u v _ =>
    one_le_cost_le (σ := σ) (rep := rep) (typ := typ) hcf hfb hbS h1l hlS u v
  refine Cslib.Probability.MarkovChain.Lamp.exists_lampPlacement_of_rate
    (X := fun i : Member M.toHadamardClass => i.Y) M.noPorts M.scale M.prod
    (ref θ₀) Adj (cost σ rep typ cf cb cS cl) (fun u v h => adj_symm h) (fun u v _ => cost_symm u v)
    hedge hcost State.lamps (fun g g' h => h) (by positivity)
    (fun α hαs hαadj m => blockEntropy_padded_le σ rep typ hcf hC hb hF hL hl
      (fun u v h => zero_le_one.trans (hcost u v h).1) (ref θ₀) α hαs hαadj m) ?_
  have : 0 ≤ cS := zero_le_one.trans (h1l.trans hlS)
  exact le_trans (by gcongr; norm_num) hN

end LampClass

end Cslib.Probability.LampChart
