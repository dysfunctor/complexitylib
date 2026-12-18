/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Closure
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Conditioning
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Support
public import Mathlib.Data.Nat.Log
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Barrier
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Compiler
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Ports
import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Sparse
import Mathlib.Tactic.Ring

/-!
# Low rank versus local exclusion sharing

The raw incidence equations of the same regular exact-cover instance are
emptied by at most two rounds of the semantic Chvátal–Gomory closure and
survive arbitrarily many rounds of bounded-width local exclusions.

The closure `roundCG` acts on sets of real points: it intersects a set with the
rounded halfspaces of all valid rational bounds on integral linear forms. It is not
the syntactic derivation system `CuttingPlanes.InCGRound`, and the theorem does not
show that one round leaves the relaxation nonempty, so the rank is at most two.

## Main results

* `coupled_flow_barrier` gives the original separation with a fixed padded
  size linear in the width times the binary word length.
-/

namespace Cslib.Logic.PL.CoupledFlow

open Finset

variable {L : Board} {d k q : ℕ}

private def zeroRow {Ω : Type} (v : V L) (j : Fin 3) : Atom (V L) Ω :=
  (v, fun _ => j = 2)

private theorem legalZero {Ω : Type} (M : View (V L) Ω) (v : V L) :
    Legal M (zeroRow v) := by
  intro w _
  simp [zeroRow, observe]

/-- Pad to a fixed row budget, then unfold all repeated occurrences.
Every vertex gets an equation with two occurrences of its false signal. -/
private theorem unpack (M : View (V L) (State L k q)) (o : V L)
    {n : ℕ} {P : (Atom (V L) (State L k q) → ℝ) → Prop} (h : Enforce M n P) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J)
        (rep : Atom (V L) (State L k q) → Option I),
      Fintype.card I = 39 * (n + L.size) ∧ Cubic H ∧ Nonempty (Encoding M H) ∧
        ∀ x ∈ roundCG (relaxation H), let a := fun i => (rep i).elim 0 x
          (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ P a := by
  obtain ⟨F, hf, hl, he⟩ := h
  let e := (Fintype.equivFin ↥F).symm
  let f : Fin n ⊕ V L → Fin 3 → Atom (V L) (State L k q) := Sum.elim
    (fun i => if hi : i.val < Fintype.card ↥F then (e ⟨i.val, hi⟩).val else zeroRow o)
    zeroRow
  have ok (i) : Legal M (f i) := by
    cases i with
    | inr v => exact legalZero M v
    | inl i =>
      simp only [f, Sum.elim_inl]
      split
      · exact hl _ (e _).property
      · exact legalZero M o
  have loc (i : Atom (V L) (State L k q)) w w' (hi : M.see i.1 w = M.see i.1 w') :
      observe M w i = observe M w' i := by simp [observe, hi]
  obtain ⟨I, J, fi, H, rep, card, hc, hE, hR⟩ :=
    realize M f Prod.fst (observe M) loc ok
  refine ⟨I, J, fi, H, rep, by simpa [V] using card, hc, hE, ?_⟩
  intro x hx
  obtain ⟨hb, rows, zero⟩ := hR x hx
  refine ⟨hb, he _ ?_ ?_⟩
  · intro v
    have hz := zero (.inr v) (by simp [f, zeroRow])
    simpa [f, zeroRow] using hz
  · intro t ht
    obtain ⟨i, hi⟩ := e.surjective ⟨t, ht⟩
    have le : Fintype.card ↥F ≤ n := by simpa using hf
    have eq : f (.inl ⟨i.val, lt_of_lt_of_le i.isLt le⟩) = t := by
      simp only [f, Sum.elim_inl, dite_eq_left i.isLt, hi]
    simpa only [eq] using rows (.inl ⟨i.val, lt_of_lt_of_le i.isLt le⟩)

private def width (d : ℕ) := Nat.log 2 (2 * (48 * d + 1)) + 1

open scoped Classical in
private theorem compiler (size : L.size = 96 * d)
    (edges : (∑ i : V L, #{j | L.edge i j}) ≤ 10000 * d)
    (p : Switch (48 * d) ≃ V L) (o : V L) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      Fintype.card I = 39 * (6000000 * d * (width d + 1) + 96 * d) ∧
      Cubic H ∧ Nonempty (Encoding (view p o (48 * d + 1)) H) ∧
      roundCG (roundCG (relaxation H)) = ∅ := by
  have := o.isLt
  have hw : 2 * (48 * d + 1) < 2 ^ width d := Nat.lt_pow_succ_log_self (by decide) _
  have h2 : -((48 * d + 1 : ℕ) : ZMod 2) = 1 := by
    have e : (48 : ZMod 2) = 0 := by decide
    push_cast
    rw [e, zero_mul, zero_add]
    decide
  have hq : -((48 * d : ℕ) : ZMod (48 * d + 1)) = 1 := by
    apply neg_eq_iff_add_eq_zero.mpr
    rw [← Nat.cast_add_one]
    exact ZMod.natCast_self (48 * d + 1)
  let q := 48 * d + 1
  obtain ⟨A, hA, ha⟩ := force_layer (q := q) p o size edges
    (n := width d) (r := 2) (by omega) (by decide) _ h2 State.x (fun _ _ => rfl)
    (fun _ _ h => ⟨h.1, h.2.2.1⟩)
  obtain ⟨B, hB, hb⟩ := force_layer (q := q) p o size edges
    hw (by omega) _ hq State.y (fun _ _ => rfl) (fun _ _ h => ⟨h.2.1, h.2.2.2⟩)
  obtain ⟨I, J, fi, H, rep, card, hc, hE, hR⟩ := unpack _ o (ha.pair hb)
  refine ⟨I, J, fi, H, card.trans ?_, hc, hE, ?_⟩
  · rw [size]
    ring
  let a (x : I → ℝ) (i) := (rep i).elim 0 x
  let s (i : V L) : Atom (V L) (State L (48 * d) q) := (i, fun w => p.symm i ∈ w.s)
  apply empty_of_two_totals (48 * d) ⟨24 * d, by omega⟩ (fun x => ∑ i, a x (s i))
    _ _ (hA.pull rep) (hB.pull rep)
  intro x hx
  obtain ⟨box, ha', hb'⟩ := hR x hx
  refine ⟨sum_nonneg fun i _ => (box (s i)).1, ?_, ?_, ?_⟩
  · calc
      _ ≤ ∑ _i : V L, (1 : ℝ) := sum_le_sum fun i _ => (box (s i)).2
      _ = _ := by simp [V, size]; ring
  · simpa only [Nat.cast_ofNat] using ha'
  · simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using hb'

/-- Original separation on distinct triples. At most two rounds of the semantic
Chvátal–Gomory closure `roundCG` over `ℝ` empty the incidence relaxation; this is
not a derivation in `CuttingPlanes.InCGRound`. Even with the additional conditioned
joint-support test, the tests can exchange excluded width-`d` patterns for
arbitrarily many rounds without refuting it. Every row has three variables. The
pair scopes of `SurvivesConditioning` and `Joint` have width `2 * d`, so at `d = 1`
they contain no complete row and from `d = 2` on they contain every row. The scopes
of `Strong` have width `d` and contain every row only for `d ≥ 3`. The count
includes padding rows. -/
public theorem coupled_flow_barrier (d : ℕ) (hd : 0 < d) :
    ∃ (I J : Type) (_ : Fintype I) (H : I → Finset J),
      Fintype.card I = 39 * (6000000 * d * (Nat.log 2 (2 * (48 * d + 1)) + 2) + 96 * d) ∧
      Cubic H ∧ (¬ ∃ a, Cover H a) ∧ roundCG (roundCG (relaxation H)) = ∅ ∧
        SurvivesConditioning H d ∧ Joint H d ∧ Strong H d := by
  obtain ⟨L, hn, hc, he⟩ := sparse_board d hd
  let p : Switch (48 * d) ≃ V L := finCongr (by omega)
  let o : V L := ⟨0, by omega⟩
  obtain ⟨I, J, fi, H, card, cub, ⟨E⟩, rank⟩ := compiler hn he p o
  have h := board_barrier hn (by omega) H p p.injective o E
  refine ⟨I, J, fi, H, card, cub, ?_, rank, h.1, h.2, h.2.strong⟩
  rintro ⟨a, ha⟩
  exact Set.notMem_empty _ (rank ▸ cover_mem_round ha)

end Cslib.Logic.PL.CoupledFlow
