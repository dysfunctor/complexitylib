/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Decision
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ShortRegisters
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Randomized logarithmic space in logarithmic space, from an evaluator

The retained-majority criterion gives a logarithmic-space decider for a paired-port family
with a logarithmic-space evaluator. Two loops over the codes below `P ^ 24`, where `P` is the
input’s prime modulus, count the retaining environments and their accepting votes. The native
evaluator is a hypothesis of this reduction.

## Main results

* `PairedTimeLayerFamily.logSize_inSpace`, `PairedTimeLayerFamily.modulus_inSpace`,
  `PairedTimeLayerFamily.startCopy_inSpace`: the data of an input in logarithmic space.
* `PairedTimeLayerFamily.EvaluatorInLogSpace.of_lists`: an evaluator from a function of lists.
* `PairedTimeLayerFamily.mem_L_of_evaluator`: an evaluator gives a decider.
* `BPL_subset_L_of_evaluator`, `RL_eq_L_of_evaluator`, `BPL_eq_L_of_evaluator`: the classes agree if
  there are evaluators.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace]
  (preprint, not peer reviewed).
-/

public section

open Matrix Cslib.LogSpaceDerandomization Turing.MultiTapeTM
    Turing.MultiTapeTM.ComputableInSpaceWithOutput Cslib.Probability Finset
    Cslib.LogSpaceDerandomization.HierarchyParams
    Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

namespace Cslib.Complexity

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}
  {HP : FourthRootHierarchyParams 16 1 16 32 8} {c : StartParams}

namespace PairedTimeLayerFamily

variable (F : PairedTimeLayerFamily enc)

/-! ### The data of an input -/

/-- `L` is computed in logarithmic space. -/
theorem logSize_inSpace :
    ComputableInSpaceWithOutput F.logSize enc encNat fun a => Nat.log2 (enc a).length := by
  have := inputLength enc
  space [PairedTimeLayerFamily.logSize]

private theorem field_mul_logSize_le (c : StartParams) (k : ℕ) :
    (fun a => c.field * F.logSize a + k) ≼ fun a => Nat.log2 (enc a).length :=
  .add (.const_mul c.field F.logSize_le) (.const k _)

/-- The prime of an input is computed in logarithmic space. -/
theorem modulus_inSpace (c : StartParams) :
    ComputableInSpaceWithOutput (F.modulus c) enc encNat fun a => Nat.log2 (enc a).length := by
  have := F.logSize_inSpace
  have h0 := budget_twoPow (enc := enc) (by space) (F.field_mul_logSize_le c 0)
  have h1 := budget_twoPow (enc := enc) (by space) (F.field_mul_logSize_le c 1)
  exact (budget_comp_linear PrimeSearch.boundedFirstPrime_inSpace
    (budget_prod (budget_natSucc h0) h1)).of_enc_eq fun _ => rfl

/-- The primary copy of the start vertex is computed in logarithmic space. -/
theorem startCopy_inSpace (HP : FourthRootHierarchyParams 16 1 16 32 8) :
    ComputableInSpaceWithOutput (F.startCopy HP) enc encNat fun a => Nat.log2 (enc a).length := by
  have hs : ComputableInSpaceWithOutput F.startNat enc encNat fun a => Nat.log2 (enc a).length := by
    obtain ⟨d, hd⟩ := F.logSize_le
    refine F.computableInLogSpace_startNat.inSpace_of_length_log ⟨d, fun a => ?_⟩
    refine le_trans (length_encNat_le_of_lt_two_pow ?_) (hd a)
    exact (F.val_start a ▸ (F.start a).isLt).trans_le (F.dim_le_two_pow a)
  exact budget_natMul hs (budget_natPow_constBase (HP.m + 1) F.logSize_inSpace F.logSize_le)

/-! ### The tests of the loop -/

/-- The digit `t` of the code `i`. -/
private def dig (c : StartParams) (t : ℕ) (p : ℕ × α) : ℕ :=
  p.1 / F.modulus c p.2 ^ t % F.modulus c p.2

/-- The frame vector `j` of the code is not zero. -/
private def nonzeroB (c : StartParams) (j : ℕ) (p : ℕ × α) : Bool :=
  decide (0 < F.dig c (8 * j + 4) p + F.dig c (8 * j + 4 + 1) p + F.dig c (8 * j + 4 + 2) p +
    F.dig c (8 * j + 4 + 3) p)

/-- The code retains the start vertex, at the coordinate `i`. -/
private def retainsB (HP : FourthRootHierarchyParams 16 1 16 32 8) (c : StartParams) (i : ℕ)
    (p : ℕ × α) : Bool :=
  decide ((F.dig c i p + F.startCopy HP p.2 * F.dig c (4 + i) p) % F.modulus c p.2 <
    (F.modulus c p.2 + 2 ^ F.logSize p.2 - 1) / 2 ^ F.logSize p.2)

/-- The code is an environment that retains the start vertex. -/
private def checkB (HP : FourthRootHierarchyParams 16 1 16 32 8) (c : StartParams)
    (p : ℕ × α) : Bool :=
  (F.nonzeroB c 0 p && (F.nonzeroB c 1 p && F.nonzeroB c 2 p)) &&
    (F.retainsB HP c 0 p && (F.retainsB HP c 1 p && (F.retainsB HP c 2 p && F.retainsB HP c 3 p)))

/-- The bound of the lengths of the codes. -/
private def codeLength (c : StartParams) (a : α) : ℕ := 24 * (c.field * F.logSize a + 1)

private abbrev LoopSpace (f : ℕ × α → Bool) : Prop :=
  ComputableInSpaceWithOutput f (encProd encNat enc) encBool
    fun p => (encNat p.1).length + Nat.log2 (enc p.2).length

private theorem ofInput {f : α → ℕ}
    (hf : ComputableInSpaceWithOutput f enc encNat fun a => Nat.log2 (enc a).length) :
    ComputableInSpaceWithOutput (fun p : ℕ × α => f p.2) (encProd encNat enc) encNat
      fun p => (encNat p.1).length + Nat.log2 (enc p.2).length :=
  budget_ofInput hf (.refl _) (.of_le fun _ => Nat.le_add_left _ _)

private theorem dig_inSpace (c : StartParams) (t : ℕ) :
    ComputableInSpaceWithOutput (F.dig c t) (encProd encNat enc) encNat
      fun p => (encNat p.1).length + Nat.log2 (enc p.2).length :=
  budget_natMod (budget_natDiv (budget_registers (.refl _))
    (budget_natPow (ofInput (F.modulus_inSpace c)) t)) (ofInput (F.modulus_inSpace c))

private theorem checkB_inSpace (c : StartParams) : LoopSpace (enc := enc) (F.checkB HP c) := by
  unfold LoopSpace
  have := ofInput (budget_twoPow F.logSize_inSpace F.logSize_le)
  have := ofInput (F.modulus_inSpace c)
  have := ofInput (F.startCopy_inSpace HP)
  have := budget_registers (encR := encNat) (encA := enc) (.refl _)
  space [checkB, nonzeroB, retainsB, dig]

private theorem digits_inSpace (c : StartParams) (l : List ℕ) :
    ComputableInSpaceWithOutput (fun p => l.map fun t => F.dig c t p) (encProd encNat enc)
      (encList encNat)
      fun p => (encNat p.1).length + Nat.log2 (enc p.2).length := by
  induction l with
  | nil => exact budget_const []
  | cons t l ih => exact budget_cons (F.dig_inSpace c t) ih

private theorem codeLength_inSpace (c : StartParams) :
    ComputableInSpaceWithOutput (F.codeLength c) enc encNat fun a => Nat.log2 (enc a).length := by
  have := F.logSize_inSpace
  space [codeLength]

private theorem codeLength_le (c : StartParams) :
    F.codeLength c ≼ fun a => Nat.log2 (enc a).length :=
  .const_mul 24 (F.field_mul_logSize_le c 1)

private theorem length_code_le (c : StartParams) {i : ℕ} {a : α} (hi : i < F.modulus c a ^ 24) :
    (encNat i).length ≤ F.codeLength c a := by
  refine length_encNat_le_of_lt_two_pow (hi.trans_le ?_)
  refine (Nat.pow_le_pow_left (modulus_le a) 24).trans_eq ?_
  rw [← pow_mul, Nat.mul_comm]
  rfl

private theorem validCoords_iff (c : StartParams) (i : ℕ) (a : α) :
    ValidCoords (digit (F.modulus c a) i) ↔
      F.nonzeroB c 0 (i, a) = true ∧ F.nonzeroB c 1 (i, a) = true ∧
        F.nonzeroB c 2 (i, a) = true := by
  have h (j : ℕ) : (fun k : Fin 4 => digit (F.modulus c a) i (8 * j + 4 + k)) ≠ 0 ↔
      F.nonzeroB c j (i, a) = true := by
    have hz (t : ℕ) : digit (F.modulus c a) i t = 0 ↔ F.dig c t (i, a) = 0 := by
      rw [← ZMod.val_eq_zero, val_digit]
      rfl
    rw [Ne, funext_iff, not_iff_comm]
    simp only [nonzeroB, decide_eq_true_eq, Fin.forall_fin_succ, Pi.zero_apply, hz]
    simp
    omega
  unfold ValidCoords
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  exact and_congr (h 0) (and_congr (h 1) (h 2))

private theorem retainsStart_iff (c : StartParams) {i : ℕ} {a : α}
    (hv : ValidCoords (digit (F.modulus c a) i)) :
    F.RetainsStart HP c a (ofCoords (digit (F.modulus c a) i)) ↔
      ∀ k < 4, F.retainsB HP c k (i, a) = true := by
  set σ := ofCoords (digit (F.modulus c a) i)
  have hcol (k : Fin 4) : (σ 0).1 k = digit (F.modulus c a) i k := by
    have h := coord_column σ 0 k
    rw [coord_ofCoords hv (by have := k.isLt; simp; omega)] at h
    simpa using h.symm
  have hfr (k : Fin 4) : (σ 0).2.val 0 k = digit (F.modulus c a) i (4 + k) := by
    have h := coord_frame σ 0 k
    rw [coord_ofCoords hv (by have := k.isLt; simp; omega)] at h
    simpa using h.symm
  have hside : side (F.modulus c a) (F.logSize a) =
      (F.modulus c a + 2 ^ F.logSize a - 1) / 2 ^ F.logSize a := Nat.ceilDiv_eq_add_pred_div _ _
  change (FrameChannel.eval (σ 0) _ ∈ retentionBox _ 4 (side _ _)) ↔ _
  rw [mem_retentionBox]
  have hk (k : Fin 4) : ((FrameChannel.eval (σ 0)
      (CopyPadding.identifier (copyBase (F.modulus c a) HP) []
        (F.startCopy HP a : ZMod (F.modulus c a))) k).val < side (F.modulus c a) (F.logSize a)) ↔
      F.retainsB HP c k (i, a) = true := by
    have he : FrameChannel.eval (σ 0) (CopyPadding.identifier (copyBase (F.modulus c a) HP) []
        (F.startCopy HP a : ZMod (F.modulus c a))) k =
        ((F.dig c k (i, a) + F.startCopy HP a * F.dig c (4 + k) (i, a) : ℕ) :
          ZMod (F.modulus c a)) := by
      simp only [FrameChannel.eval, CopyPadding.identifier, List.foldl_nil, Fin.sum_univ_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcol, hfr]
      push_cast
      simp [digit, dig]
    rw [he, ZMod.val_natCast, hside, retainsB, decide_eq_true_eq]
  constructor
  · exact fun h k hk4 => (hk ⟨k, hk4⟩).1 (h ⟨k, hk4⟩)
  · exact fun h k => (hk k).2 (h k k.isLt)

private theorem checkB_iff (c : StartParams) (i : ℕ) (a : α) :
    F.checkB HP c (i, a) = true ↔ ValidCoords (digit (F.modulus c a) i) ∧
      F.RetainsStart HP c a (ofCoords (digit (F.modulus c a) i)) := by
  have h4 : (∀ k < 4, F.retainsB HP c k (i, a) = true) ↔
      F.retainsB HP c 0 (i, a) = true ∧ F.retainsB HP c 1 (i, a) = true ∧
        F.retainsB HP c 2 (i, a) = true ∧ F.retainsB HP c 3 (i, a) = true := by
    constructor
    · exact fun h => ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)⟩
    · rintro ⟨h0, h1, h2, h3⟩ k hk
      interval_cases k <;> assumption
  rw [checkB, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true, Bool.and_eq_true, ← F.validCoords_iff c i a, ← h4]
  exact and_congr_right fun hv => (F.retainsStart_iff c hv).symm

variable {F}

/-- The encoded environment is of logarithmic length. -/
private theorem length_environmentCode_le (c : StartParams) (a : α)
    (σ : Environment (F.modulus c a) 3) :
    (encList encNat (environmentCode σ)).length ≤ 24 * (2 * (c.field * F.logSize a + 1) + 2) := by
  have h (l : List ℕ) : (encList encNat (l.map fun t => (coord σ t).val)).length ≤
      l.length * (2 * (c.field * F.logSize a + 1) + 2) := by
    induction l with
    | nil => simp
    | cons t l ih =>
      have ht : (encNat (coord σ t).val).length ≤ c.field * F.logSize a + 1 :=
        length_encNat_le_of_lt_two_pow ((ZMod.val_lt _).trans_le (modulus_le a))
      rw [List.map_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      enc_len
  exact (h (List.range 24)).trans_eq (by rw [List.length_range])

/-- An evaluator from an approximation with finitely many values, such as a digit prefix of fixed
length. -/
theorem EvaluatorInLogSpace.of_approx {β : Type} [Finite β] {encB : β ↪ List Bool}
    (approx : (Σ a : α, Environment (F.modulus c a) 3) → β) (value : β → ℝ)
    (hc : ComputableInLogSpace approx (F.encQuery c) encB)
    (h : ∀ a σ, F.RetainsStart HP c a σ →
      |value (approx ⟨a, σ⟩) - F.startEstimate HP c a σ| < 1 / 8) :
    F.EvaluatorInLogSpace HP c := by
  classical
  refine ⟨fun q => decide (1 / 2 < value (approx q)),
    (ComputableInLogSpace.of_finite (encIn := encB) fun b => decide (1 / 2 < value b)).comp hc,
    ⟨fun a σ hr he => ?_, fun a σ hr he => ?_⟩⟩
  · have := (abs_lt.1 (h a σ hr)).1
    exact decide_eq_true (by linarith)
  · have := (abs_lt.1 (h a σ hr)).2
    exact decide_eq_false (by linarith)

/-- An evaluator from a function of lists of naturals and the input, within space that is linear in
the list and logarithmic in the input. Only the codes of environments matter for its values. -/
theorem EvaluatorInLogSpace.of_lists (eval : List ℕ × α → Bool)
    (hc : ComputableInSpaceWithOutput eval (encProd (encList encNat) enc) encBool
      fun p => (encList encNat p.1).length + Nat.log2 (enc p.2).length)
    (h : F.IsEvaluator HP c fun q => eval (environmentCode q.2, q.1)) :
    F.EvaluatorInLogSpace HP c := by
  let m (a : α) : ℕ := 24 * (2 * (c.field * F.logSize a + 1) + 2)
  have hm : m ≼ fun a => Nat.log2 (enc a).length :=
    .const_mul 24 (.add (.const_mul 2 (F.field_mul_logSize_le c 1)) (.const 2 _))
  let Short (p : List ℕ × α) : Prop := (encList encNat p.1).length ≤ m p.2
  have hs := hc.restrict_short hm Short fun _ hp => hp
  let φ (q : Σ a : α, Environment (F.modulus c a) 3) : {p // Short p} :=
    ⟨(environmentCode q.2, q.1), length_environmentCode_le c q.1 q.2⟩
  have hφ : ComputableInLogSpace φ (F.encQuery c)
      ((Function.Embedding.subtype Short).trans (encProd (encList encNat) enc)) :=
    .of_eq fun _ => rfl
  exact ⟨_, hs.comp hφ, h⟩

/-- **An evaluator gives a decider**: if members have an acceptance probability of at least `2 / 3`
and non-members of at most `1 / 3`, and the estimates are evaluated in logarithmic space, then the
problem is in `L`. -/
theorem mem_L_of_evaluator (hv : c.Valid HP) (hE : F.EvaluatorInLogSpace HP c)
    (hA : ∀ a, (a ∈ A → 2 / 3 ≤ F.potential a (F.start a)) ∧
      (a ∉ A → F.potential a (F.start a) ≤ 1 / 3)) : A ∈ L enc := by
  classical
  obtain ⟨eval, hlog, he⟩ := hE
  let φ (p : ℕ × α) : Σ a : α, Environment (F.modulus c a) 3 :=
    ⟨p.2, ofCoords (digit (F.modulus c p.2) p.1)⟩
  let good (p : ℕ × α) : Bool :=
    if (if decide ((encNat p.1).length ≤ F.codeLength c p.2) then F.checkB HP c p else false)
      then eval (φ p) else false
  have hgood : LoopSpace (enc := enc) good :=
    guard_short (F.digits_inSpace c (List.range 24)) (F.checkB_inSpace c)
      (fun p hp => by
        obtain ⟨hval, -⟩ := (F.checkB_iff c p.1 p.2).1 hp
        change encProd (encList encNat) enc (environmentCode (ofCoords _), p.2) = _
        rw [environmentCode_ofCoords_digit hval]
        rfl)
      hlog (F.codeLength_inSpace c) (F.codeLength_le c)
  have hM : ComputableInSpaceWithOutput (fun a => F.modulus c a ^ 24) enc encNat
      fun a => Nat.log2 (enc a).length := budget_natPow (F.modulus_inSpace c) 24
  have h₁ := hM.countWith (F.checkB_inSpace (HP := HP) c)
  have h₂ := hM.countWith hgood
  have hdec := budget_natLt h₁ (budget_natMul (budget_const 2) h₂)
  have hcount₁ (a : α) : ((List.range (F.modulus c a ^ 24)).countP fun i => F.checkB HP c (i, a)) =
      #(univ.filter fun σ => F.RetainsStart HP c a σ) :=
    countP_environments _ _ fun i _ => F.checkB_iff c i a
  have hcount₂ (a : α) : ((List.range (F.modulus c a ^ 24)).countP fun i => good (i, a)) =
      #(univ.filter fun σ => F.RetainsStart HP c a σ ∧ eval ⟨a, σ⟩ = true) := by
    refine countP_environments _ _ fun i hi => ?_
    have hs := F.length_code_le c hi
    simp only [good, decide_eq_true hs, ite_true]
    rw [← and_assoc, ← F.checkB_iff c i a]
    by_cases hck : F.checkB HP c (i, a) = true <;> simp [hck, φ]
  obtain ⟨t, k, hdec, -⟩ := hdec.weaken (S₁ := fun a => Nat.log2 (enc a).length)
    (.of_le_linear 2 0 fun a => by omega)
  refine ⟨_, ⟨t, k, hdec⟩, fun a => ?_⟩
  rw [retainedMajority_iff_of_evaluator hv he hA a, decide_eq_true_eq, hcount₁, hcount₂]

end PairedTimeLayerFamily

/-! ### The classes -/

/-- **`BPL ⊆ L` from evaluators**: for valid constants, if the estimates of every paired-port family
are evaluated in logarithmic space, then every problem in `BPL` is in `L`. -/
theorem BPL_subset_L_of_evaluator (hv : c.Valid HP)
    (hE : ∀ F : PairedTimeLayerFamily enc, F.EvaluatorInLogSpace HP c) : BPL enc ⊆ L enc :=
  fun _ h => by
    obtain ⟨F, hF⟩ := exists_pairedTimeLayerFamily_of_mem_BPL h
    exact PairedTimeLayerFamily.mem_L_of_evaluator hv (hE F) hF

/-- **`BPL = L` from evaluators.** -/
theorem BPL_eq_L_of_evaluator (hv : c.Valid HP)
    (hE : ∀ F : PairedTimeLayerFamily enc, F.EvaluatorInLogSpace HP c) : BPL enc = L enc :=
  (BPL_subset_L_of_evaluator hv hE).antisymm L_subset_BPL

/-- **`RL = L` from evaluators.** -/
theorem RL_eq_L_of_evaluator (hv : c.Valid HP)
    (hE : ∀ F : PairedTimeLayerFamily enc, F.EvaluatorInLogSpace HP c) : RL enc = L enc :=
  (RL_subset_BPL.trans (BPL_subset_L_of_evaluator hv hE)).antisymm L_subset_RL

end Cslib.Complexity
