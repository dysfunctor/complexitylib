/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.A0PP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.UnitaryOracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TQBF
import CslibFrontier.Computability.Complexity.Classes.PP.Oracle.Space
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Counting
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.RealifiedTrace
import CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Counting upper bound and `PSPACE` collapse for unitary-oracle `QMA`

Relative to the coherent permutation unitary oracle `U_A = languageUnitaryOracle A` induced by any
classical language oracle `A : Set (List Bool)`, every well-formed query acts as a real `0`–`1`
computational-basis permutation determined by a single `FP^A` word query. Plugging this action into
the shared realified acceptance-operator and trace-of-powers engine in
`CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.RealifiedTrace` yields
`QMA^{U_A} ⊆ A₀PP^A ⊆ PP^A`, `QMA^{U_A} ⊆ PSPACE` for every `A ∈ PSPACE`, and the collapse
`QMA^{U_TQBF} = QCMA^{U_TQBF} = BQP^{U_TQBF} = PSPACE`.

The `TQBF` collapse (`QMAWithUnitaryOracle_TQBF_collapse` and
`exists_QMAWithUnitaryOracle_eq_QCMAWithUnitaryOracle`) is a library-original Baker–Gill–Solovay-
style combination of the relativized counting bound and `TQBF` `PSPACE`-completeness; neither
[Aaronson and Kuperberg][AaronsonKuperberg2007] (background for the `QMA^U` / `QCMA^U`
unitary-oracle model) nor [Marriott and Watrous][MarriottWatrous2005] (unrelativized
`QMA ⊆ A₀PP ⊆ PP`) states or proves this collapse.

## Main results

* `Cslib.Complexity.QMAWithUnitaryOracle_languageUnitaryOracle_subset_A0PPWithOracle`:
  `QMA^{U_A} ⊆ A₀PP^A` for every classical language oracle `A`.
* `Cslib.Complexity.QMAWithUnitaryOracle_languageUnitaryOracle_subset_PPWithOracle`:
  `QMA^{U_A} ⊆ PP^A` for every classical language oracle `A`.
* `Cslib.Complexity.QMAWithUnitaryOracle_languageUnitaryOracle_subset_PSPACE`:
  `QMA^{U_A} ⊆ PSPACE` whenever `A ∈ PSPACE`.
* `Cslib.Complexity.QMAWithUnitaryOracle_TQBF_collapse`:
  `QMA^{U_TQBF} = QCMA^{U_TQBF} = BQP^{U_TQBF} = PSPACE`.
* `Cslib.Complexity.exists_QMAWithUnitaryOracle_eq_QCMAWithUnitaryOracle`:
  existence of a unitary oracle collapsing `QMA^U = QCMA^U = BQP^U = PSPACE`.

## References

* [S. Aaronson, G. Kuperberg, *Quantum Versus Classical Proofs and Advice*][AaronsonKuperberg2007]
* [D. Aharonov, *A simple proof that Toffoli and Hadamard are quantum universal*][Aharonov2003]
* [C. Marriott, J. Watrous, *Quantum Arthur–Merlin games*][MarriottWatrous2005]
* [M. Vyalyi, *QMA = PP implies that PP contains PH*][Vyalyi2003]
-/

public section

namespace Cslib.Quantum

open Finset Matrix Module Turing.MultiTapeTM

/-! ### Coherent permutation-oracle query semantics -/

private theorem im_languageUnitaryOracle_eq_zero (A : Set (List Bool)) (k : ℕ)
    (y x : Fin k → Bool) :
    ((languageUnitaryOracle A k : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x).im = 0 := by
  rw [languageUnitaryOracle_apply, Gate.ofPerm_apply]
  split_ifs <;> simp

private noncomputable def uQueryAction (A : Set (List Bool)) (q : UnitaryOracleQueryCode)
    (s : List Bool) : List Bool × Bool :=
  open Classical in
  if decide (2 ≤ q.wires.length) && q.ctrl.elim true (fun c => s.getD c false) then
    let qBits := (q.wires.take (q.wires.length - 1)).map fun w => s.getD w false
    let t := q.wires.getD (q.wires.length - 1) 0
    let ans := (decodeQueryWord qBits).elim false fun w => decide (w ∈ A)
    (s.set t (s.getD t false ^^ ans), false)
  else (s, false)

private theorem uQueryAction_length (A : Set (List Bool)) (q : UnitaryOracleQueryCode)
    (s : List Bool) : (uQueryAction A q s).1.length = s.length := by
  unfold uQueryAction
  split_ifs <;> simp [List.length_set]

private theorem eval_controlled_ofPerm_ket {m k : ℕ} (σ : Equiv.Perm (Fin k → Bool))
    (e : Fin (k + 1) ↪ Fin m) (x : Fin m → Bool) :
    (⟨k + 1, Gate.controlledGate (Gate.ofPerm σ), e⟩ : PlacedGate m).eval (ket x) =
      ket (if x (e 0) then
        (splitEquiv e).symm (Fin.cons true (σ (Fin.tail (x ∘ e))), (splitEquiv e x).2)
      else x) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, Gate.controlledGate_apply,
    Gate.ofPerm_apply, ket_apply]
  cases hx0 : x (e 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_apply, hx0]
    by_cases hyx : y = x
    · subst hyx
      simp [hx0]
    · rw [ite_eq_right hyx]
      by_cases hagree : ∀ j, (¬∃ i, e i = j) → y j = x j
      · rw [ite_eq_left hagree]
        by_cases hy0 : y (e 0) = false
        · have hne : ¬(y (e 0) ≠ false) := not_not.mpr hy0
          rw [ite_eq_right hne]
          have hcomp : y ∘ e ≠ x ∘ e := fun hc => hyx (funext fun j => by
            by_cases hj : ∃ i, e i = j
            · obtain ⟨i, rfl⟩ := hj; exact congrFun hc i
            · exact hagree j hj)
          exact ite_eq_right hcomp
        · exact ite_eq_left hy0
      · exact ite_eq_right hagree
  · simp only [↓reduceIte, Function.comp_apply, hx0]
    set x' := (splitEquiv e).symm (Fin.cons true (σ (Fin.tail (x ∘ e))), (splitEquiv e x).2)
    have hx'e : x' ∘ e = Fin.cons true (σ (Fin.tail (x ∘ e))) := by
      have h := (splitEquiv e).apply_symm_apply
        (Fin.cons true (σ (Fin.tail (x ∘ e))), (splitEquiv e x).2)
      exact congrArg Prod.fst h
    have hx'off : ∀ j, (¬∃ i, e i = j) → x' j = x j := by
      intro j hj
      have h := (splitEquiv e).apply_symm_apply
        (Fin.cons true (σ (Fin.tail (x ∘ e))), (splitEquiv e x).2)
      exact congrFun (congrArg Prod.snd h) ⟨j, hj⟩
    by_cases hyx' : y = x'
    · subst hyx'
      have hy0 : x' (e 0) = true := congrFun hx'e 0
      have htail : Fin.tail (x' ∘ e) = σ (Fin.tail (x ∘ e)) := by
        rw [hx'e]; exact Fin.tail_cons _ _
      rw [ite_eq_left rfl, ite_eq_left hx'off]
      simp only [hy0, ne_eq, not_true_eq_false, ↓reduceIte, Bool.true_eq_false, htail]
    · rw [ite_eq_right hyx']
      by_cases hagree : ∀ j, (¬∃ i, e i = j) → y j = x j
      · rw [ite_eq_left hagree]
        by_cases hy0 : y (e 0) = true
        · have hne : ¬(y (e 0) ≠ true) := not_not.mpr hy0
          rw [ite_eq_right hne, ite_eq_right (by decide : ¬(true = false))]
          have htail_ne : Fin.tail (y ∘ e) ≠ σ (Fin.tail (x ∘ e)) := by
            intro htail
            apply hyx'
            funext j
            by_cases hj : ∃ i, e i = j
            · obtain ⟨i, rfl⟩ := hj
              have hc : y ∘ e = x' ∘ e := by
                rw [hx'e]
                funext l
                refine Fin.cases ?_ (fun r => ?_) l
                · exact hy0
                · exact congrFun htail r
              exact congrFun hc i
            · exact (hagree j hj).trans (hx'off j hj).symm
          exact ite_eq_right htail_ne
        · exact ite_eq_left hy0
      · exact ite_eq_right hagree

private theorem eval_placedGate_one_ket {m k : ℕ} (e : Fin k ↪ Fin m) (x : Fin m → Bool) :
    (⟨k, 1, e⟩ : PlacedGate m).eval (ket x) = ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, Submonoid.coe_one,
    Matrix.one_apply, ket_apply]
  by_cases hyx : y = x
  · subst hyx
    simp
  · rw [ite_eq_right hyx]
    by_cases hagree : ∀ j, (¬∃ i, e i = j) → y j = x j
    · rw [ite_eq_left hagree]
      have hne : y ∘ e ≠ x ∘ e := fun h => hyx (funext fun j => by
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          exact congrFun h i
        · exact hagree j hj)
      exact ite_eq_right hne
    · exact ite_eq_right hagree

private theorem languageUnitaryOracle_eq_one_of_lt_two (A : Set (List Bool)) {k : ℕ} (hk : k < 2) :
    languageUnitaryOracle A k = 1 := by
  rw [languageUnitaryOracle_apply]
  match k, hk with
  | 0, _ | 1, _ =>
    exact Subtype.ext (by
      ext y x'
      simp only [Submonoid.coe_one, Matrix.one_apply, languageUnitaryPerm, Gate.ofPerm_apply,
        Equiv.refl_apply]
      by_cases h : y = x' <;> simp [h])

private theorem languageUnitaryPerm_apply_emb {m a : ℕ} (A : Set (List Bool))
    {q : UnitaryOracleQueryCode} (hq : q.WellFormed m) (hlen : q.wires.length = a + 2)
    (x : Fin m → Bool) (e : Fin (a + 2) ↪ Fin m)
    (he : ∀ i, e i = UnitaryOracleQueryCode.targetEmb hq ((Fin.castOrderIso hlen.symm).toEquiv i)) :
    let t := q.wires.getD (q.wires.length - 1) 0
    have ht : t < m := by
      have hlt : q.wires.length - 1 < q.wires.length := by omega
      rw [show t = q.wires[q.wires.length - 1] from List.getD_eq_getElem q.wires 0 hlt]
      exact hq.2.1 _ (List.getElem_mem hlt)
    let qBits := (q.wires.take (q.wires.length - 1)).map fun w => (List.ofFn x).getD w false
    let ans := open Classical in (decodeQueryWord qBits).elim false fun w => decide (w ∈ A)
    e (Fin.last (a + 1)) = ⟨t, ht⟩ ∧
    languageUnitaryPerm A (a + 2) (x ∘ e) =
      Function.update (x ∘ e) (Fin.last (a + 1)) (x ⟨t, ht⟩ ^^ ans) := by
  intro t ht qBits ans
  have hlast : e (Fin.last (a + 1)) = ⟨t, ht⟩ := by
    apply Fin.ext
    have hlt : q.wires.length - 1 < q.wires.length := by omega
    rw [he, UnitaryOracleQueryCode.targetEmb, wiresToEmb_apply_val]
    dsimp only [t]
    rw [List.getD_eq_getElem q.wires 0 hlt]
    congr 1
    simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast, Fin.val_last]
    omega
  have hqBits_eq : qBits = List.ofFn (Fin.init (x ∘ e)) := by
    apply List.ext_getElem
    · simp only [qBits, List.length_map, List.length_take, List.length_ofFn, hlen]
      omega
    · intro i hi₁ hi₂
      simp only [List.length_ofFn] at hi₂
      have hiw : i < q.wires.length := by omega
      have hwi : q.wires[i] < m := hq.2.1 _ (List.getElem_mem hiw)
      simp only [qBits, List.getElem_map, List.getElem_take, List.getElem_ofFn, Fin.init,
        Function.comp_apply, List.getD_ofFn_of_lt x hwi false, he]
      rfl
  refine ⟨hlast, ?_⟩
  simp only [languageUnitaryPerm, Equiv.coe_fn_mk, Function.comp_apply, hlast]
  congr 2
  rw [languageOracleBit, ← hqBits_eq]

private theorem eval_query_languageUnitaryOracle_ket {m : ℕ} (A : Set (List Bool))
    (q : UnitaryOracleQueryCode) (hq : q.WellFormed m) (x : Fin m → Bool) :
    (q.toPlacedGate (languageUnitaryOracle A) hq).eval (ket x) =
      ket (if h : 2 ≤ q.wires.length ∧ q.ctrl.elim true (fun c => (List.ofFn x).getD c false) then
        let t := q.wires.getD (q.wires.length - 1) 0
        have ht : t < m := by
          have hlt : q.wires.length - 1 < q.wires.length := by omega
          rw [show t = q.wires[q.wires.length - 1] from List.getD_eq_getElem q.wires 0 hlt]
          exact hq.2.1 _ (List.getElem_mem hlt)
        let qBits := (q.wires.take (q.wires.length - 1)).map fun w => (List.ofFn x).getD w false
        let ans := open Classical in (decodeQueryWord qBits).elim false fun w => decide (w ∈ A)
        Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ ans)
      else x) := by
  rcases q with ⟨inv, ctrl, wires⟩
  cases ctrl with
  | none =>
    simp only [UnitaryOracleQueryCode.toPlacedGate, Option.elim_none, and_true]
    rw [languageUnitaryOracle_inv, Bool.cond_self]
    by_cases hlen : 2 ≤ wires.length
    · rw [dite_eq_left hlen, languageUnitaryOracle_apply, PlacedGate.eval_ofPerm_ket]
      congr 1
      obtain ⟨a, ha⟩ : ∃ a, wires.length = a + 2 := ⟨wires.length - 2, by omega⟩
      let t := wires.getD (wires.length - 1) 0
      have ht : t < m := by
        have hlt : wires.length - 1 < wires.length := by omega
        rw [show t = wires[wires.length - 1] from List.getD_eq_getElem wires 0 hlt]
        exact hq.2.1 _ (List.getElem_mem hlt)
      let qBits := (wires.take (wires.length - 1)).map fun w => (List.ofFn x).getD w false
      let ans := open Classical in (decodeQueryWord qBits).elim false fun w => decide (w ∈ A)
      have hgen : ∀ (k : ℕ) (hk : k = a + 2) (e : Fin k ↪ Fin m),
          (∀ i : Fin (a + 2), e (Fin.cast hk.symm i) =
            UnitaryOracleQueryCode.targetEmb hq ((Fin.castOrderIso ha.symm).toEquiv i)) →
          (splitEquiv e).symm (languageUnitaryPerm A k (x ∘ e), (splitEquiv e x).2) =
            Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ ans) := by
        intro k hk e he
        subst hk
        obtain ⟨hlast, hpa⟩ := languageUnitaryPerm_apply_emb A hq ha x e he
        rw [hpa, splitEquiv_symm_update, hlast]
      exact hgen wires.length ha (UnitaryOracleQueryCode.targetEmb hq) fun _ => rfl
    · rw [dite_eq_right hlen, languageUnitaryOracle_eq_one_of_lt_two A (not_le.mp hlen)]
      exact eval_placedGate_one_ket _ x
  | some c =>
    have hcm : c < m := (hq.2.2 c rfl).1
    have hget_c : (List.ofFn x).getD c false = x ⟨c, hcm⟩ := List.getD_ofFn_of_lt x hcm false
    simp only [UnitaryOracleQueryCode.toPlacedGate, Option.elim_some, hget_c]
    rw [languageUnitaryOracle_inv, Bool.cond_self]
    by_cases hlen : 2 ≤ wires.length
    · rw [languageUnitaryOracle_apply, eval_controlled_ofPerm_ket]
      have he0 : UnitaryOracleQueryCode.controlledEmb hq rfl 0 = ⟨c, hcm⟩ := Fin.ext rfl
      rw [he0]
      by_cases hxc : x ⟨c, hcm⟩ = true
      · rw [ite_eq_left hxc, dite_eq_left ⟨hlen, hxc⟩]
        congr 1
        obtain ⟨a, ha⟩ : ∃ a, wires.length = a + 2 := ⟨wires.length - 2, by omega⟩
        let t := wires.getD (wires.length - 1) 0
        have ht : t < m := by
          have hlt : wires.length - 1 < wires.length := by omega
          rw [show t = wires[wires.length - 1] from List.getD_eq_getElem wires 0 hlt]
          exact hq.2.1 _ (List.getElem_mem hlt)
        let qBits := (wires.take (wires.length - 1)).map fun w => (List.ofFn x).getD w false
        let ans := open Classical in (decodeQueryWord qBits).elim false fun w => decide (w ∈ A)
        have hgen : ∀ (k : ℕ) (hk : k = a + 2) (e : Fin (k + 1) ↪ Fin m),
            e 0 = ⟨c, hcm⟩ →
            (∀ i : Fin (a + 2), e (Fin.cast hk.symm i).succ =
              UnitaryOracleQueryCode.targetEmb hq ((Fin.castOrderIso ha.symm).toEquiv i)) →
            (splitEquiv e).symm (Fin.cons true (languageUnitaryPerm A k (Fin.tail (x ∘ e))),
              (splitEquiv e x).2) =
              Function.update x ⟨t, ht⟩ (x ⟨t, ht⟩ ^^ ans) := by
          intro k hk e he0' he
          subst hk
          let eTail : Fin (a + 2) ↪ Fin m :=
            ⟨fun i => e i.succ, fun _ _ hij => Fin.succ_injective _ (e.injective hij)⟩
          obtain ⟨hlast, hpa⟩ := languageUnitaryPerm_apply_emb A hq ha x eTail he
          have hcons : Fin.cons true (languageUnitaryPerm A (a + 2) (Fin.tail (x ∘ e))) =
              Function.update (x ∘ e) (Fin.last (a + 1)).succ (x ⟨t, ht⟩ ^^ ans) := by
            have htail : Fin.tail (x ∘ e) = x ∘ eTail := rfl
            rw [htail, hpa]
            funext i
            refine Fin.cases (by simp [he0', hxc]) (fun j => ?_) i
            by_cases hj : j = Fin.last (a + 1)
            · subst hj
              rw [Fin.cons_succ, Function.update_self, Function.update_self]
            · have hsne : j.succ ≠ (Fin.last (a + 1)).succ := fun h => hj (Fin.succ_injective _ h)
              rw [Fin.cons_succ, Function.update_of_ne hj, Function.update_of_ne hsne]
              rfl
          rw [hcons, splitEquiv_symm_update]
          exact congrArg (fun idx => Function.update x idx _) hlast
        exact hgen wires.length ha (UnitaryOracleQueryCode.controlledEmb hq rfl) he0 fun _ => rfl
      · rw [ite_eq_right hxc, dite_eq_right fun h => hxc h.2]
    · rw [dite_eq_right fun h => hlen h.1,
        languageUnitaryOracle_eq_one_of_lt_two A (not_le.mp hlen), Gate.controlledGate_one]
      exact eval_placedGate_one_ket _ x

private theorem eval_query_languageUnitaryOracle_monomial (A : Set (List Bool)) {k : ℕ}
    (q : UnitaryOracleQueryCode) (hq : q.WellFormed k) (x : Fin k → Bool) :
    ∃ x' : Fin k → Bool,
      List.ofFn x' = (uQueryAction A q (List.ofFn x)).1 ∧
      (q.toPlacedGate (languageUnitaryOracle A) hq).eval (ket x) =
        (if (uQueryAction A q (List.ofFn x)).2 then (-1 : ℂ) else 1) • ket x' := by
  by_cases hact : 2 ≤ q.wires.length ∧ q.ctrl.elim true (fun c => (List.ofFn x).getD c false)
  · have hact_bool : (decide (2 ≤ q.wires.length) &&
        q.ctrl.elim true (fun c => (List.ofFn x).getD c false)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact hact
    have ht : q.wires.getD (q.wires.length - 1) 0 < k := by
      have hlt : q.wires.length - 1 < q.wires.length := by omega
      rw [List.getD_eq_getElem q.wires 0 hlt]
      exact hq.2.1 _ (List.getElem_mem hlt)
    let qBits := (q.wires.take (q.wires.length - 1)).map fun w => (List.ofFn x).getD w false
    let ans := open Classical in (decodeQueryWord qBits).elim false fun w => decide (w ∈ A)
    refine ⟨Function.update x ⟨q.wires.getD (q.wires.length - 1) 0, ht⟩
        (x ⟨q.wires.getD (q.wires.length - 1) 0, ht⟩ ^^ ans), ?_, ?_⟩
    · simp only [uQueryAction, hact_bool, ↓reduceIte,
        List.getD_ofFn_of_lt x ht false, List.set_ofFn x ⟨_, ht⟩, qBits, ans]
    · rw [eval_query_languageUnitaryOracle_ket A q hq x, dite_eq_left hact]
      simp only [uQueryAction, hact_bool, ↓reduceIte, Bool.false_eq_true, one_smul, qBits, ans]
  · have hact_bool : (decide (2 ≤ q.wires.length) &&
        q.ctrl.elim true (fun c => (List.ofFn x).getD c false)) = false := by
      rw [Bool.eq_false_iff]
      intro heq
      rw [Bool.and_eq_true, decide_eq_true_eq] at heq
      exact hact heq
    refine ⟨x, ?_, ?_⟩
    · simp only [uQueryAction, hact_bool, Bool.false_eq_true, ↓reduceIte]
    · rw [eval_query_languageUnitaryOracle_ket A q hq x, dite_eq_right hact]
      simp only [uQueryAction, hact_bool, Bool.false_eq_true, ↓reduceIte, one_smul]

end Cslib.Quantum

namespace Cslib.Complexity

open Finset Probability Quantum _root_.Turing.MultiTapeTM

/-! ### `FP^A` certification for `uQueryAction` -/

private def uQueryProg (p : UnitaryOracleQueryCode × List Bool) :
    WordQueryComp Unit (List Bool × Bool) :=
  let q := p.1
  let s := p.2
  if decide (2 ≤ q.wires.length) && q.ctrl.elim true (fun c => s.getD c false) then
    let qBits := (q.wires.take (q.wires.length - 1)).map fun w => s.getD w false
    let t := q.wires.getD (q.wires.length - 1) 0
    match decodeQueryWord qBits with
    | none => pure (s, false)
    | some w => (fun ans => (s.set t (s.getD t false ^^ ans), false)) <$> queryBit w
  else pure (s, false)

private theorem interpret_uQueryProg (A : Set (List Bool)) (q : UnitaryOracleQueryCode)
    (s : List Bool) :
    OracleComp.interpret (m := Id) (languageOracle A) (uQueryProg (q, s)) =
      uQueryAction A q s := by
  dsimp only [uQueryProg, uQueryAction]
  by_cases h : (decide (2 ≤ q.wires.length) && q.ctrl.elim true (fun c => s.getD c false)) = true
  · rw [ite_eq_left h, ite_eq_left h]
    cases hdec : decodeQueryWord
        ((q.wires.take (q.wires.length - 1)).map fun w => s.getD w false) with
    | none =>
      rw [Option.elim_none, Bool.xor_false]
      set t := q.wires.getD (q.wires.length - 1) 0
      by_cases ht : t < s.length
      · rw [List.getD_eq_getElem s false ht, List.set_getElem_self]
        rfl
      · rw [List.set_eq_of_length_le (not_lt.mp ht)]
        rfl
    | some w =>
      rw [OracleComp.interpret_map, Option.elim_some]
      change (s.set _ (s.getD _ false ^^
        OracleComp.interpret (m := Id) (languageOracle A) (queryBit w)), false) = _
      rw [interpret_queryBit]
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

private theorem length_uQueryProg_le (q : UnitaryOracleQueryCode) (s : List Bool)
    (res : List Bool × Bool)
    (hres : res ∈ OracleComp.support
      (OracleComp.interpret ProbOracleComp.query (uQueryProg (q, s)))) :
    res.1.length ≤ s.length := by
  dsimp only [uQueryProg] at hres
  split_ifs at hres with h
  · cases hdec : decodeQueryWord
        ((q.wires.take (q.wires.length - 1)).map fun w => s.getD w false) with
    | none =>
      rw [hdec, OracleComp.interpret_pure] at hres
      obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
      exact le_rfl
    | some w =>
      rw [hdec, OracleComp.interpret_map] at hres
      obtain ⟨ans, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
      simp [List.length_set]
  · rw [OracleComp.interpret_pure] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    exact le_rfl

private theorem computableInPolyTime_uQueryUpdate :
    ComputableInPolyTime
      (fun pa : (UnitaryOracleQueryCode × List Bool) × Bool =>
        let t := pa.1.1.wires.getD (pa.1.1.wires.length - 1) 0
        (if t < pa.1.2.length then
          pa.1.2.take t ++ (pa.1.2.getD t false ^^ pa.2) :: pa.1.2.drop (t + 1)
        else pa.1.2, false))
      (encProd (encProd encUnitaryOracleQueryCode encBits) encBool) (encProd encBits encBool) := by
  open scoped UnitaryOracleQueryCode in
  polytime

private theorem isOraclePPTOn_uQueryProg :
    IsOraclePPTOn (encProd encUnitaryOracleQueryCode encBits) (encProd encBits encBool)
      (fun p => OracleComp.interpret ProbOracleComp.query (uQueryProg p)) := by
  open scoped UnitaryOracleQueryCode in
  have hstep_eq (p : UnitaryOracleQueryCode × List Bool) :
      OracleComp.interpret ProbOracleComp.query (uQueryProg p) =
      let q := p.1
      let s := p.2
      let qBits := (q.wires.take (q.wires.length - 1)).map fun w => s.getD w false
      let t := q.wires.getD (q.wires.length - 1) 0
      if (decide (2 ≤ q.wires.length) && q.ctrl.elim true (fun c => s.getD c false)) &&
          (decodeQueryWord qBits).isSome then
        (fun ans =>
          (if t < s.length then
            s.take t ++ (s.getD t false ^^ ans) :: s.drop (t + 1)
          else s, false)) <$>
          OracleComp.interpret ProbOracleComp.query (queryBit ((decodeQueryWord qBits).getD []))
      else pure (s, false) := by
    rcases p with ⟨q, s⟩
    dsimp only [uQueryProg]
    by_cases h :
        (decide (2 ≤ q.wires.length) && q.ctrl.elim true (fun c => s.getD c false)) = true
    · rw [ite_eq_left h, h, Bool.true_and]
      cases hdec : decodeQueryWord
          ((q.wires.take (q.wires.length - 1)).map fun w => s.getD w false) with
      | none => simp
      | some w =>
        simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, OracleComp.interpret_map,
          List.set_eq_take_append_cons_drop]
    · rw [ite_eq_right h, Bool.eq_false_iff.mpr h, Bool.false_and]
      simp
  have hqBits : ComputableInPolyTime
      (fun p : UnitaryOracleQueryCode × List Bool =>
        (p.1.wires.take (p.1.wires.length - 1)).map fun w => p.2.getD w false)
      (encProd encUnitaryOracleQueryCode encBits) encBits := by polytime
  have _ := computableInPolyTime_decodeQueryWord hqBits
  simp only [hstep_eq]
  refine IsOraclePPTOn.cond (by polytime) ?_
    (by polytime : ComputableInPolyTime
      (fun p : UnitaryOracleQueryCode × List Bool => (p.2, false))
      (encProd encUnitaryOracleQueryCode encBits) (encProd encBits encBool)).isOraclePPTOn
  exact (isOraclePPTOn_queryBit (by polytime)).map_with computableInPolyTime_uQueryUpdate

/-! ### `QMA^{U_A} ⊆ A₀PP^A ⊆ PP^A`, `PSPACE` containment, and `TQBF` collapse -/

/-- **`QMA^{U_A} ⊆ A₀PP^A`** for every classical language oracle `A : Set (List Bool)`:
specializes the realified acceptance-operator and trace-of-powers engine to the coherent
permutation oracle `languageUnitaryOracle A`. -/
theorem QMAWithUnitaryOracle_languageUnitaryOracle_subset_A0PPWithOracle
    {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) :
    QMAWithUnitaryOracle (languageUnitaryOracle A) enc ⊆ A0PPWithOracle A enc :=
  QMAWithUnitaryOracle_subset_A0PPWithOracle_of_realMonomial A (languageUnitaryOracle A)
    (im_languageUnitaryOracle_eq_zero A) (uQueryAction A) (uQueryAction_length A)
    (eval_query_languageUnitaryOracle_monomial A) uQueryProg isOraclePPTOn_uQueryProg
    length_uQueryProg_le (interpret_uQueryProg A) enc

/-- **`QMA^{U_A} ⊆ PP^A`** for every classical language oracle `A : Set (List Bool)`:
immediate corollary of `QMA^{U_A} ⊆ A₀PP^A` and `A₀PP^A ⊆ PP^A`. -/
theorem QMAWithUnitaryOracle_languageUnitaryOracle_subset_PPWithOracle
    {α : Type} (A : Set (List Bool)) (enc : α ↪ List Bool) :
    QMAWithUnitaryOracle (languageUnitaryOracle A) enc ⊆ PPWithOracle A enc :=
  (QMAWithUnitaryOracle_languageUnitaryOracle_subset_A0PPWithOracle A enc).trans
    (A0PPWithOracle_subset_PPWithOracle A enc)

/-- **`QMA^{U_A} ⊆ PSPACE` whenever `A ∈ PSPACE`**: follows from `QMA^{U_A} ⊆ PP^A` and
`PP^A ⊆ PSPACE`. -/
theorem QMAWithUnitaryOracle_languageUnitaryOracle_subset_PSPACE
    {α : Type} {A : Set (List Bool)} (hA : A ∈ PSPACE encBits) (enc : α ↪ List Bool) :
    QMAWithUnitaryOracle (languageUnitaryOracle A) enc ⊆ PSPACE enc :=
  (QMAWithUnitaryOracle_languageUnitaryOracle_subset_PPWithOracle A enc).trans
    (PPWithOracle_subset_PSPACE hA)

/-- **Collapse relative to `U_{TQBF}`**:
`QMA^{U_TQBF} = QCMA^{U_TQBF} = BQP^{U_TQBF} = PSPACE`. -/
theorem QMAWithUnitaryOracle_TQBF_collapse :
    let U := languageUnitaryOracle (encQBF '' TQBF)
    QMAWithUnitaryOracle U encBits = QCMAWithUnitaryOracle U encBits ∧
    QCMAWithUnitaryOracle U encBits = BQPWithUnitaryOracle U encBits ∧
    BQPWithUnitaryOracle U encBits = PSPACE encBits := by
  dsimp only
  set A := encQBF '' TQBF
  set U := languageUnitaryOracle A
  have h1 : PSPACE encBits ⊆ BQPWithUnitaryOracle U encBits :=
    ((BQPWithOracle_eq_PSPACE image_TQBF_pspaceComplete encBits).symm.subset).trans
      (BQPWithOracle_subset_BQPWithUnitaryOracle A encBits)
  have h2 : BQPWithUnitaryOracle U encBits ⊆ QCMAWithUnitaryOracle U encBits :=
    BQPWithUnitaryOracle_subset_QCMAWithUnitaryOracle U encBits
  have h3 : QCMAWithUnitaryOracle U encBits ⊆ QMAWithUnitaryOracle U encBits :=
    QCMAWithUnitaryOracle_subset_QMAWithUnitaryOracle U encBits
  have h4 : QMAWithUnitaryOracle U encBits ⊆ PSPACE encBits :=
    QMAWithUnitaryOracle_languageUnitaryOracle_subset_PSPACE image_TQBF_pspaceComplete.1 encBits
  have hBQP : BQPWithUnitaryOracle U encBits = PSPACE encBits :=
    Set.Subset.antisymm (h2.trans (h3.trans h4)) h1
  have hQCMA : QCMAWithUnitaryOracle U encBits = BQPWithUnitaryOracle U encBits :=
    Set.Subset.antisymm (h3.trans (h4.trans h1)) h2
  have hQMA : QMAWithUnitaryOracle U encBits = QCMAWithUnitaryOracle U encBits :=
    Set.Subset.antisymm (h4.trans (h1.trans h2)) h3
  exact ⟨hQMA, hQCMA, hBQP⟩

/-- **Existence of a collapsing unitary oracle**: there exists a unitary oracle `U` relative to
which `QMA^U = QCMA^U = BQP^U = PSPACE`. -/
theorem exists_QMAWithUnitaryOracle_eq_QCMAWithUnitaryOracle :
    ∃ U : UnitaryOracle,
      QMAWithUnitaryOracle U encBits = QCMAWithUnitaryOracle U encBits ∧
      QCMAWithUnitaryOracle U encBits = BQPWithUnitaryOracle U encBits ∧
      BQPWithUnitaryOracle U encBits = PSPACE encBits :=
  ⟨languageUnitaryOracle (encQBF '' TQBF), QMAWithUnitaryOracle_TQBF_collapse⟩

end Cslib.Complexity
