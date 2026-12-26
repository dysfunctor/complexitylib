/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.P.FirstOrder
public import CslibFrontier.Computability.Complexity.Classes.Space
public import CslibFrontier.Logics.FirstOrder.Operator.PartialFixedPoint
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Logics.FirstOrder.Encoding.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-space evaluation of ordered FO(PFP)

Every fixed ordered FO(PFP) formula is evaluated on finite structures by a native multi-tape
Turing machine in polynomial space (`Cslib.Complexity.PSPACE`).

By the finite powerset pigeonhole bound (`Cslib.Logic.FO.PFP.iterate_two_pow_eq_interpretation`),
an arity-`k` partial fixed point on a universe of size `n` is completely determined by iterating
its `n ^ k`-bit truth-table transformer `2 ^ (n ^ k)` times from `[]` and checking whether one
more application leaves the `n ^ k`-bit table unchanged. Although `2 ^ (n ^ k)` is exponential in
`n`, its binary representation (`ComputableInPolyTime.binary_two_pow`) and every intermediate
`n ^ k`-bit truth table have length polynomial in `n ≤ |encStructure a|`, so
`ComputableInPolySpace.iterate` and `ComputableInPolySpace.natFold` certify native polynomial
space directly.

## Main definitions

* `Cslib.Logic.FO.PFP.ModelChecker.eval`: bounded truth-table evaluator for ordered FO(PFP).
* `Cslib.Logic.FO.PFP.ModelChecker.modelChecker`: complete sentence decider including shape and
  universe-size checks.

## Main results

* `Cslib.Logic.FO.PFP.ModelChecker.eval_eq_true_iff`: exact agreement between `eval` and
  `PFP.interpretation` on every canonical ordered structure.
* `Cslib.Logic.FO.PFP.ModelChecker.computableInPolySpace_eval`,
  `computableInPolySpace_modelChecker`: native polynomial-space certificates.
* `Cslib.Logic.FO.Ordered.PFPDefinable.encodedLanguage_mem_PSPACE`: **`FO(PFP) ⊆ PSPACE`**
  on canonically ordered finite structures [Vardi1982], [Immerman1999, Chapter 10, Section 10.2].

## References

* [M. Y. Vardi, *The Complexity of Relational Query Languages*][Vardi1982].
* [N. Immerman, *Descriptive Complexity*, Chapter 10, Section 10.2][Immerman1999].
-/

public section

universe u v w

open FirstOrder Language Turing.MultiTapeTM

namespace Cslib.Logic.FO.PFP.ModelChecker

open Cslib.Logic.FO.LFP.ModelChecker
  (relIndex termValue valuesIndex relBit foEval tableOf tableRelation relations
   relations_cons length_tableOf tableRelation_tableOf tableRelation_iterate_tableOf
   valuesIndex_val sum_elim_val option_elim_val termValue_eq
   computableInPolyTime_termValue computableInPolyTime_valuesIndex)

variable {L : Language.{u, v}} [L.IsRelational]

/-- Bounded polynomial-space evaluator for ordered FO(PFP). Each arity-`k` partial fixed point
iterates its `a.card ^ k`-bit truth-table step `2 ^ (a.card ^ k)` times from `[]` and returns the
table if and only if it is fixed by one further step. -/
@[expose] def eval (v : Vocabulary L) : {Γ : List ℕ} → {α : Type w} →
    PFP.Formula (Ordered.language L) Γ α → EncodedStructure → List (List Bool) → (α → ℕ) → Bool
  | _, _, .ofFO φ, a, _, σ => foEval v a σ φ Fin.elim0
  | _, _, .rel r ts, a, tables, σ =>
    (tables.getD (relIndex r) []).getD
      (valuesIndex a.card (fun j => termValue a.card σ (ts j))) false
  | _, _, .neg φ, a, tables, σ => !eval v φ a tables σ
  | _, _, .conj φ ψ, a, tables, σ => eval v φ a tables σ && eval v ψ a tables σ
  | _, _, .ex φ, a, tables, σ =>
    (List.range a.card).any (fun x => eval v φ a tables (Option.elim · x σ))
  | _, _, .op k body ts, a, tables, σ =>
    let stepFn := fun table : List Bool =>
      tableOf a.card k (fun xs => eval v (body 0) a (table :: tables) (Sum.elim σ xs))
    let final := (stepFn^[2 ^ (a.card ^ k)]) []
    if stepFn final == final then
      final.getD (valuesIndex a.card (fun j => termValue a.card σ (ts j))) false
    else false

/-! ### Correctness of the bounded truth-table evaluator -/

private theorem tableRelation_eq_iff {n k : ℕ} {u w : List Bool}
    (hu : u.length = n ^ k) (hw : w.length = n ^ k) :
    tableRelation n k u = tableRelation n k w ↔ u = w := by
  constructor
  · intro heq
    refine List.ext_getElem (hu.trans hw.symm) fun i hi₁ hi₂ => ?_
    let xs : Fin k → Fin n := finFunctionFinEquiv.symm ⟨i, hu ▸ hi₁⟩
    have hidx : tupleIndex xs = i := by
      simp only [xs, tupleIndex, Equiv.apply_symm_apply]
    have hmem := Set.ext_iff.mp heq xs
    simp only [tableRelation, Set.mem_ofPred_eq, hidx, List.getD_eq_getElem _ _ hi₁,
      List.getD_eq_getElem _ _ hi₂] at hmem
    exact Bool.eq_iff_iff.mpr hmem
  · intro h; rw [h]

private theorem length_iterate_tableStep {n k : ℕ} {f : List Bool → (Fin k → ℕ) → Bool}
    {m : ℕ} (hm : 1 ≤ m) :
    ((fun t => tableOf n k (f t))^[m] []).length = n ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm, Function.iterate_succ_apply']
  exact length_tableOf n k _

/-- The bounded evaluator decides exact FO(PFP) realization on the decoded canonical ordered
structure for every unrestricted formula, including arbitrary non-monotone nested fixed points. -/
theorem eval_eq_true_iff (v : Vocabulary L) {a : EncodedStructure} (hn : 2 ≤ a.card)
    {Γ : List ℕ} {α : Type w} (φ : PFP.Formula (Ordered.language L) Γ α)
    (tables : List (List Bool)) (σ : α → Fin a.card) :
    letI := v.decode a
    letI : Fact (2 ≤ a.card) := ⟨hn⟩
    eval v φ a tables (fun x => (σ x : ℕ)) = true ↔
      φ.Realize PFP.interpretation (relations Γ a.card tables) σ := by
  let _ := v.decode a
  let _ : Fact (2 ≤ a.card) := ⟨hn⟩
  induction φ generalizing tables with
  | @ofFO Γ' α' ψ =>
    exact LFP.ModelChecker.eval_eq_true_iff v hn
      (Operator.Formula.ofFO ψ : LFP.RawFormula (Ordered.language L) Γ' α') rfl tables σ
  | @rel Γ' α' _ r ts =>
    exact LFP.ModelChecker.eval_eq_true_iff v hn
      (Operator.Formula.rel r ts : LFP.RawFormula (Ordered.language L) Γ' α') rfl tables σ
  | neg ψ ih =>
    simpa only [eval, Bool.not_eq_true', ← Bool.not_eq_true, Operator.Formula.realize_neg]
      using not_congr (ih tables σ)
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
    simpa only [eval, Bool.and_eq_true, Operator.Formula.realize_conj] using
      and_congr (ih₁ tables σ) (ih₂ tables σ)
  | ex ψ ih =>
    simp only [eval, List.any_eq_true, List.mem_range, Operator.Formula.realize_ex]
    exact ⟨fun ⟨x, hx, heval⟩ =>
        ⟨⟨x, hx⟩, (ih tables _).mp (option_elim_val σ ⟨x, hx⟩ ▸ heval)⟩,
      fun ⟨x, hx⟩ => ⟨x, x.isLt, option_elim_val σ x ▸ (ih tables _).mpr hx⟩⟩
  | @op Γ' α' k body ts ih =>
    have hop : Operator.Formula.op k body ts = PFP.pfp (body 0) ts := by
      unfold PFP.pfp; congr 1 with i : 1; rw [Subsingleton.elim i 0]
    let stepFn : List Bool → List Bool := fun table =>
      tableOf a.card k (fun xs => eval v (body 0) a (table :: tables)
        (Sum.elim (fun x => (σ x : ℕ)) xs))
    have hbody (table : List Bool) (xs : Fin k → Fin a.card) :
        eval v (body 0) a (table :: tables)
            (Sum.elim (fun x => (σ x : ℕ)) (fun j => (xs j : ℕ))) = true ↔
          xs ∈ PFP.step (body 0) (relations Γ' a.card tables) σ (tableRelation a.card k table) := by
      simp only [sum_elim_val, ih 0 (table :: tables) (Sum.elim σ xs), PFP.step]
      exact iff_of_eq <| congrArg ((body 0).Realize PFP.interpretation · _)
        (relations_cons Γ' a.card k table tables)
    have hstep (table : List Bool) :=
      tableRelation_tableOf
        (stepBody := fun xs => eval v (body 0) a (table :: tables)
          (Sum.elim (fun x => (σ x : ℕ)) xs))
        (hbody table)
    have hiter := tableRelation_iterate_tableOf
      (stepBody := fun table xs => eval v (body 0) a (table :: tables)
        (Sum.elim (fun x => (σ x : ℕ)) xs))
      hbody
    let M := 2 ^ (a.card ^ k)
    let final := stepFn^[M] []
    have hfix_iff : (stepFn final == final) = true ↔
        PFP.step (body 0) (relations Γ' a.card tables) σ
          ((PFP.step (body 0) (relations Γ' a.card tables) σ)^[M] ∅) =
          (PFP.step (body 0) (relations Γ' a.card tables) σ)^[M] ∅ := by
      rw [beq_iff_eq, ← tableRelation_eq_iff (length_tableOf a.card k _)
        (length_iterate_tableStep Nat.one_le_two_pow), hstep, hiter]
    rw [hop, PFP.realize_pfp (body 0) ts, PFP.iterate_two_pow_eq_interpretation]
    simp only [Fintype.card_fin]
    change (if stepFn final == final then
        final.getD (valuesIndex a.card (fun j => termValue a.card (fun x => (σ x : ℕ)) (ts j)))
          false
      else false) = true ↔ _
    by_cases hbeq : (stepFn final == final) = true
    · rw [ite_eq_left hbeq, ite_eq_left (hfix_iff.mp hbeq)]
      simp only [termValue_eq, valuesIndex_val]
      change (fun j => (ts j).realize σ) ∈ tableRelation a.card k final ↔ _
      rw [hiter]
    · rw [ite_eq_right hbeq, ite_eq_right (mt hfix_iff.mpr hbeq)]
      simp

/-! ### Polynomial-space certification of `eval` and `modelChecker` -/

section PolySpaceCert

open ComputableInPolySpace

private theorem fold_snoc_eq_map (f : ℕ → Bool) :
    ∀ m, m.fold (fun i _ acc => acc ++ [f i]) [] = (List.range m).map f
  | 0 => by simp
  | m + 1 => by
      rw [Nat.fold_succ, fold_snoc_eq_map f m, List.range_succ, List.map_append, List.map_singleton]

private theorem mapRangeToBits_polySpace {γ : Type} {enc : γ ↪ List Bool}
    {n : γ → ℕ} {f : γ → ℕ → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolySpace (fun p : γ × ℕ => f p.1 p.2) (encProd enc encUnary) encBool) :
    ComputableInPolySpace (fun y => (List.range (n y)).map (f y)) enc encBits :=
  (rangeFold (fun acc b => acc ++ [b]) [] (bound := n) hn hf (of_polyTime (by polytime))
    (by growth_poly) fun y m hm => by
      rw [fold_snoc_eq_map (f y) m]
      simpa only [encBits_apply, List.length_map, List.length_range] using hm).congr
    fun y => fold_snoc_eq_map (f y) (n y)

private theorem iterate_pair_snd {α β : Type} (step : α → β → β) (x : α) (b : β) (m : ℕ) :
    ((fun p : α × β => (p.1, step p.1 p.2))^[m] (x, b)) = (x, (step x)^[m] b) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']

private theorem computableInPolySpace_pfp_op {γ : Type} {α : Type w} {enc : γ ↪ List Bool}
    {a : γ → EncodedStructure} {σ : γ → α → ℕ} {k : ℕ}
    (ts : Fin k → (Ordered.language L).Term α)
    (stepFn : γ → List Bool → List Bool)
    (hlen_step : ∀ y t, (stepFn y t).length = (a y).card ^ k)
    (ha : ComputableInPolyTime a enc encStructure)
    (hσ : ∀ x, ComputableInPolyTime (fun y => σ y x) enc encUnary)
    (htableStep : ComputableInPolySpace (fun p : γ × List Bool => stepFn p.1 p.2)
      (encProd enc encBits) encBits) :
    ComputableInPolySpace
      (fun y =>
        let final := (stepFn y)^[2 ^ ((a y).card ^ k)] []
        if stepFn y final == final then
          final.getD (valuesIndex (a y).card (fun j => termValue (a y).card (σ y) (ts j))) false
        else false)
      enc encBool := by
  rcases isEmpty_or_nonempty γ with hγ | ⟨⟨y₀⟩⟩
  · exact of_polyTime (ComputableInPolyTime.of_finite _)
  let _ : Inhabited γ := ⟨y₀⟩
  have hiterPair : ComputableInPolySpace
      (fun y => (fun p : γ × List Bool => (p.1, stepFn p.1 p.2))^[2 ^ ((a y).card ^ k)] (y, []))
      enc (encProd enc encBits) :=
    iterate (by polytime)
      (id'.prod (of_polyTime (f := fun _ : γ => ([] : List Bool)) (by polytime)))
      ((of_polyTime (f := fun p : γ × List Bool => p.1) (by polytime)).prod htableStep)
      (B := fun y => 2 * (enc y).length + (a y).card ^ k + 2) (by growth_poly) fun y m _ => by
      rw [iterate_pair_snd]
      simp only [length_encProd, encBits_apply]
      cases m with
      | zero => simp; omega
      | succ m =>
        rw [Function.iterate_succ_apply', hlen_step]
        omega
  have hfinal : ComputableInPolySpace (fun y => (stepFn y)^[2 ^ ((a y).card ^ k)] [])
      enc encBits :=
    ((of_polyTime (f := fun p : γ × List Bool => p.2) (by polytime)).comp hiterPair).congr
      fun y => by rw [iterate_pair_snd]
  have hcond : ComputableInPolySpace
      (fun y => stepFn y ((stepFn y)^[2 ^ ((a y).card ^ k)] []) ==
        (stepFn y)^[2 ^ ((a y).card ^ k)] []) enc encBool :=
    (of_polyTime (f := fun p : List Bool × List Bool => p.1 == p.2) (by polytime)).comp
      ((htableStep.comp (id'.prod hfinal)).prod hfinal)
  have hlookup : ComputableInPolySpace
      (fun y => ((stepFn y)^[2 ^ ((a y).card ^ k)] []).getD
        (valuesIndex (a y).card (fun j => termValue (a y).card (σ y) (ts j))) false)
      enc encBool :=
    (of_polyTime (ComputableInPolyTime.bitsGetD false)).comp
      (hfinal.prod (of_polyTime (computableInPolyTime_valuesIndex (encStructure_card_polyTime ha)
        fun j => computableInPolyTime_termValue (ts j) (encStructure_card_polyTime ha) hσ)))
  exact hcond.ite hlookup (of_polyTime (by polytime))

/-- Every fixed ordered FO(PFP) formula's bounded evaluator is computable in native polynomial
space, uniformly in polynomial-time input structures, table stacks, and assignments. -/
theorem computableInPolySpace_eval (v : Vocabulary L) {Γ : List ℕ} {α : Type w}
    (φ : PFP.Formula (Ordered.language L) Γ α) :
    ∀ {γ : Type} {enc : γ ↪ List Bool} {a : γ → EncodedStructure}
      {tables : γ → List (List Bool)} {σ : γ → α → ℕ},
      ComputableInPolyTime a enc encStructure →
      ComputableInPolyTime tables enc (encList encBits) →
      (∀ x, ComputableInPolyTime (fun y => σ y x) enc encUnary) →
      ComputableInPolySpace (fun y => eval v φ (a y) (tables y) (σ y)) enc encBool := by
  induction φ with
  | @ofFO Γ' α' ψ =>
    intro γ enc a tables σ ha ht hσ
    exact (of_polyTime (LFP.ModelChecker.computableInPolyTime_eval v
      (Operator.Formula.ofFO ψ : LFP.RawFormula (Ordered.language L) Γ' α') ha ht hσ)).congr
      fun _ => rfl
  | @rel Γ' α' _ r ts =>
    intro γ enc a tables σ ha ht hσ
    exact (of_polyTime (LFP.ModelChecker.computableInPolyTime_eval v
      (Operator.Formula.rel r ts : LFP.RawFormula (Ordered.language L) Γ' α') ha ht hσ)).congr
      fun _ => rfl
  | neg ψ ih =>
    intro γ enc a tables σ ha ht hσ
    exact (of_polyTime ComputableInPolyTime.bool_not).comp (ih ha ht hσ)
  | conj ψ₁ ψ₂ ih₁ ih₂ =>
    intro γ enc a tables σ ha ht hσ
    exact (of_polyTime ComputableInPolyTime.bool_and).comp ((ih₁ ha ht hσ).prod (ih₂ ha ht hσ))
  | ex ψ ih =>
    intro γ enc a tables σ ha ht hσ
    refine anyRange (by polytime) ?_
    refine ih (by polytime) (by polytime) fun z => ?_
    cases z with
    | none => polytime
    | some x =>
      have hx := hσ x
      polytime
  | @op Γ' α' k body ts ih =>
    intro γ enc a tables σ ha ht hσ
    let stepFn (y : γ) (table : List Bool) : List Bool :=
      tableOf (a y).card k
        (fun xs => eval v (body 0) (a y) (table :: tables y) (Sum.elim (σ y) xs))
    have htableStep : ComputableInPolySpace (fun p : γ × List Bool => stepFn p.1 p.2)
        (encProd enc encBits) encBits := by
      refine mapRangeToBits_polySpace (by polytime) ?_
      refine ih 0 (by polytime) (by polytime) fun z => ?_
      cases z with
      | inl x =>
        have hx := hσ x
        polytime
      | inr j => polytime
    exact computableInPolySpace_pfp_op ts stepFn (fun y _ => length_tableOf (a y).card k _) ha hσ
      htableStep

/-- Decide a fixed FO(PFP) sentence, rejecting malformed relation tables and universes `< 2`. -/
@[expose] def modelChecker (v : Vocabulary L) (φ : PFP.Formula (Ordered.language L) [] Empty)
    (a : EncodedStructure) : Bool :=
  v.checkShape a && (decide (2 ≤ a.card) && eval v φ a [] Empty.elim)

/-- The complete FO(PFP) sentence decision procedure runs in native polynomial space. -/
theorem computableInPolySpace_modelChecker (v : Vocabulary L)
    (φ : PFP.Formula (Ordered.language L) [] Empty) :
    ComputableInPolySpace (modelChecker v φ) encStructure encBool := by
  have hshape : ComputableInPolySpace (v.checkShape) encStructure encBool :=
    of_polyTime v.computableInPolyTime_checkShape
  have hge2 : ComputableInPolySpace (fun a : EncodedStructure => decide (2 ≤ a.card))
      encStructure encBool :=
    of_polyTime (by polytime)
  have hev : ComputableInPolySpace (fun a : EncodedStructure => eval v φ a [] Empty.elim)
      encStructure encBool :=
    computableInPolySpace_eval v φ (by polytime) (by polytime) (fun x => x.elim)
  have hband := of_polyTime ComputableInPolyTime.bool_and
  exact hband.comp (hshape.prod (hband.comp (hge2.prod hev)))

end PolySpaceCert

end Cslib.Logic.FO.PFP.ModelChecker

namespace Cslib.Logic.FO.Ordered

open Cslib.Complexity PFP.ModelChecker

/-- **`FO(PFP) ⊆ PSPACE`** [Vardi1982], [Immerman1999, Chapter 10, Section 10.2]: every ordered
FO(PFP)-definable query has its canonical source-only encoded language in native `PSPACE`. -/
theorem PFPDefinable.encodedLanguage_mem_PSPACE {L : Language} [L.IsRelational]
    (v : Vocabulary L) {K : Query L} (hK : PFPDefinable K) :
    K.encodedLanguage v ∈ PSPACE encStructure := by
  obtain ⟨φ, hφ⟩ := hK
  refine ⟨modelChecker v φ, computableInPolySpace_modelChecker v φ, fun a => ?_⟩
  simp only [Query.encodedLanguage, Set.mem_ofPred_eq, modelChecker, Bool.and_eq_true,
    Vocabulary.checkShape_eq_true_iff, decide_eq_true_eq]
  have hrels : @LFP.ModelChecker.relations [] a.card [] = ScopedEnv.empty := by
    ext k r
    exact nomatch r
  have hempty : (fun x : Empty => (Empty.elim x : Fin a.card).val) = Empty.elim :=
    Subsingleton.elim _ _
  refine and_congr_right fun _ => ?_
  by_cases hn : 2 ≤ a.card
  · have heval := eval_eq_true_iff v hn φ [] (Empty.elim : Empty → Fin a.card)
    rw [hrels, hempty] at heval
    simp [hn, (hφ (decoded v a hn)).trans heval.symm]
  · simp [hn]

end Cslib.Logic.FO.Ordered
