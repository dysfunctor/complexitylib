/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.TreewidthSeparator
public import CslibFrontier.Foundations.Combinatorics.ValiantSeriesParallel
import CslibFrontier.Computability.Circuit.Program

/-!
# Valiant series-parallel (VSP) circuits and cut-bounded separators

Defines Valiant series-parallel (VSP) circuits via not-necessarily-injective non-crossing level
labelings on all circuit wires (including input wires), and lifts the combinatorial depth-reduction
theorem `Cslib.IsValiantSPLabeling.exists_sdiff_grading` to bounded-fan-in circuits:

* `Cslib.Circuits.wireEdges`: directed wire-dependency edge set of a circuit on all wires
  (`Wire n C.size`, inputs and gates).
* `Cslib.Circuits.IsValiantSPCircuit`: existence of a Valiant series-parallel level labeling
  `ℓ : Wire n C.size → ℕ` (`Cslib.IsValiantSPLabeling (wireEdges C) ℓ`).
* `Cslib.Circuits.ValiantSPLinearSize`: languages computable by linear-size (`≤ c * (n + 1)`)
  Valiant series-parallel `σ`-circuits.
* `Cslib.Circuits.exists_circuit_valiantSP_separator`: for any fan-in-`≤ r` (`1 ≤ r`) VSP circuit
  `C` and integer `k ≥ 1`, cutting at most `(r * C.size) / k` gates leaves every wire with at most
  `r ^ (2 ^ k - 2)` boundary dependencies (`residualWireDep`) and every gate with at most
  `r ^ (2 ^ k - 1)` check dependencies (`gateCheckWireDep`), without requiring bounded undirected
  treewidth.

## Main definitions

* `Cslib.Circuits.wireEdges`
* `Cslib.Circuits.IsValiantSPCircuit`
* `Cslib.Circuits.ValiantSPLinearSize`

## Main results

* `Cslib.Circuits.exists_circuit_valiantSP_separator`

## References

* [L. G. Valiant, *Graph-Theoretic Arguments in Low-Level Complexity*][Valiant1977] (paywalled;
  uninspected locally, historical credit only)
* [M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, and S. Schneider,
  *Nondeterministic Extensions of the Strong Exponential Time Hypothesis and Consequences for
  Non-reducibility*][CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016]
-/

public section

namespace Cslib.Circuits

/-! ### Directed wire DAG and Valiant series-parallel circuit class -/

/-- Directed wire-dependency edge set of a circuit `C : Circuit σ n m` on all circuit wires
(`Wire n C.size`, including both input wires `.input i` and gate wires `.gate j`): there is a
directed edge `(w, .gate j)` whenever gate `j` reads wire `w` on some input port. -/
@[expose] def wireEdges {σ : Signature} {n m : ℕ} (C : Circuit σ n m) :
    Finset (Wire n C.size × Wire n C.size) :=
  Finset.univ.biUnion fun j : Fin C.size =>
    Finset.univ.image fun a : Fin (σ.Arity (C.program.lines j).op) =>
      ((C.program.lines j).wires a, Wire.gate j)

/-- A circuit `C : Circuit σ n m` is *Valiant series-parallel (VSP)* when its directed wire DAG
`wireEdges C` (on all input and gate wires `Wire n C.size`) admits a not-necessarily-injective
Valiant series-parallel level labeling `ℓ : Wire n C.size → ℕ` (`Cslib.IsValiantSPLabeling`). -/
@[expose] def IsValiantSPCircuit {σ : Signature} {n m : ℕ} (C : Circuit σ n m) : Prop :=
  ∃ ℓ : Wire n C.size → ℕ, Cslib.IsValiantSPLabeling (wireEdges C) ℓ

/-- Languages decidable by linear-size Valiant series-parallel `σ`-circuits: there exists a
constant `c` such that every slice `L.slice n` is computed by a Valiant series-parallel circuit of
size at most `c * (n + 1)`. -/
@[expose] def ValiantSPLinearSize {σ : Signature} (I : Interpretation σ Bool) :
    Set (Language Bool) :=
  {L | ∃ c : ℕ, ∀ n, ∃ C : Circuit σ n 1,
    C.Computes I (single (L.slice n)) ∧ C.size ≤ c * (n + 1) ∧ IsValiantSPCircuit C}

/-! ### Cut-bounded separator for Valiant series-parallel circuits -/

/-- **Valiant series-parallel circuit separator / depth-reduction lemma**: every fan-in-`≤ r`
(`1 ≤ r`) Valiant series-parallel circuit `C : Circuit σ n 1` and parameter `k ≥ 1` admit a gate
cut `Cut : Finset (Fin C.size)` of size at most `(r * C.size) / k` such that:
1. every wire `w` depends on at most `r ^ (2 ^ k - 2)` cut-bounded boundary wires
   (`residualWireDep C Cut w`), and
2. every gate `j` has at most `r ^ (2 ^ k - 1)` cut-bounded check dependencies
   (`gateCheckWireDep C Cut j`). -/
theorem exists_circuit_valiantSP_separator {σ : Signature} {n : ℕ}
    (C : Circuit σ n 1) {r : ℕ} (hr : 1 ≤ r) (hfan : C.FanInAtMost r)
    (hvsp : IsValiantSPCircuit C) {k : ℕ} (hk : 1 ≤ k) :
    ∃ Cut : Finset (Fin C.size),
      Cut.card ≤ (r * C.size) / k ∧
      (∀ w : Wire n C.size, (residualWireDep C Cut w).card ≤ r ^ (2 ^ k - 2)) ∧
      (∀ j : Fin C.size, (gateCheckWireDep C Cut j).card ≤ r ^ (2 ^ k - 1)) := by
  obtain ⟨ℓ, hℓ⟩ := hvsp
  have hEcard : (wireEdges C).card ≤ r * C.size :=
    Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun j _ => Finset.card_image_le.trans <| by
        simpa using Program.fanInAtMost_iff.1 hfan j).trans (by simp [mul_comm])
  obtain ⟨F, -, hFcard, g, hg⟩ := hℓ.exists_sdiff_grading hk
  let Cut : Finset (Fin C.size) :=
    Finset.univ.filter fun j : Fin C.size => Wire.gate j ∈ F.image Prod.snd
  have hCutF : Cut.card ≤ F.card :=
    (Finset.card_le_card_of_injOn Wire.gate
      (fun _ hj => (Finset.mem_filter.1 hj).2)
      (fun _ _ _ _ h => Wire.gate.inj h)).trans Finset.card_image_le
  have hCutCard : Cut.card ≤ (r * C.size) / k :=
    (Nat.le_div_iff_mul_le hk).2 <|
      (Nat.mul_le_mul_right k hCutF).trans <| (mul_comm _ _).trans_le (hFcard.trans hEcard)
  have hres_g : ∀ w : Wire n C.size, (residualWireDep C Cut w).card ≤ r ^ g w :=
    C.program.wire_induction
      (fun _ => by
        rw [residualWireDep_input, Finset.card_singleton]
        exact Nat.one_le_pow _ _ hr)
      (fun j ih => by
        by_cases hj : j ∈ Cut
        · rw [residualWireDep_gate_of_mem C Cut hj, Finset.card_singleton]
          exact Nat.one_le_pow _ _ hr
        · rw [residualWireDep_gate_of_notMem C Cut hj]
          rcases Nat.eq_zero_or_pos (σ.Arity (C.program.lines j).op) with h0 | hpos
          · have : IsEmpty (Fin (σ.Arity (C.program.lines j).op)) := h0 ▸ Fin.isEmpty
            simp
          · have hlt (a : Fin (σ.Arity (C.program.lines j).op)) :
                g ((C.program.lines j).wires a) < g (.gate j) :=
              hg.2 _ <| Finset.mem_sdiff.2
                ⟨Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
                    Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩⟩,
                  fun hF => hj <| Finset.mem_filter.2
                    ⟨Finset.mem_univ _, Finset.mem_image.2 ⟨_, hF, rfl⟩⟩⟩
            have hle := Finset.card_biUnion_le.trans <|
              (Finset.sum_le_sum fun a _ =>
                (ih a).trans (Nat.pow_le_pow_right hr (Nat.le_sub_one_of_lt (hlt a)))).trans <|
              (by simp : ∑ _a : Fin (σ.Arity (C.program.lines j).op), r ^ (g (.gate j) - 1) =
                σ.Arity (C.program.lines j).op * r ^ (g (.gate j) - 1)).trans_le <|
              Nat.mul_le_mul_right _ (Program.fanInAtMost_iff.1 hfan j)
            exact hle.trans_eq (by
              rw [← pow_succ', Nat.sub_add_cancel (Nat.zero_lt_of_lt (hlt ⟨0, hpos⟩))]) )
  have hres : ∀ w : Wire n C.size, (residualWireDep C Cut w).card ≤ r ^ (2 ^ k - 2) := fun w =>
    (hres_g w).trans (Nat.pow_le_pow_right hr (Nat.le_sub_one_of_lt (hg.1 w)))
  have hpow2 : 2 ≤ 2 ^ k := (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by omega) hk)
  refine ⟨Cut, hCutCard, hres, fun j => ?_⟩
  have hchk : (gateCheckWireDep C Cut j).card ≤ r * r ^ (2 ^ k - 2) :=
    Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum fun _ _ => hres _).trans <|
      (by simp : ∑ _a : Fin (σ.Arity (C.program.lines j).op), r ^ (2 ^ k - 2) =
        σ.Arity (C.program.lines j).op * r ^ (2 ^ k - 2)).trans_le <|
      Nat.mul_le_mul_right _ (Program.fanInAtMost_iff.1 hfan j)
  exact hchk.trans_eq (by rw [← pow_succ', show 2 ^ k - 2 + 1 = 2 ^ k - 1 by omega])

/-! ### Non-vacuity and boundary witnesses -/

/-- Positive non-injective witness and concrete separator instantiation: a 4-gate synchronous
`K_{2,2}` layered circuit in `fullSignature 2 Bool` admits a non-injective 3-level VSP labeling
(inputs at level `0`, first layer at level `1`, second layer at level `2`), and at `k = 3` admits a
strictly sub-size cut `Cut.card ≤ 2 < 4`. -/
private example :
    ∃ C : Circuit (fullSignature 2 Bool) 2 1,
      C.size = 4 ∧ IsValiantSPCircuit C ∧
      ∃ Cut : Finset (Fin C.size),
        Cut.card ≤ 2 ∧
        (∀ w : Wire 2 C.size, (residualWireDep C Cut w).card ≤ 64) ∧
        (∀ j : Fin C.size, (gateCheckWireDep C Cut j).card ≤ 128) := by
  let g0 : Line (fullSignature 2 Bool) 2 0 :=
    ⟨.fn fun t => t 0 && t 1, fun i => if i.val = 0 then .input 0 else .input 1⟩
  let g1 : Line (fullSignature 2 Bool) 2 1 :=
    ⟨.fn fun t => t 0 || t 1, fun i => if i.val = 0 then .input 0 else .input 1⟩
  let g2 : Line (fullSignature 2 Bool) 2 2 :=
    ⟨.fn fun t => t 0 ^^ t 1, fun i => if i.val = 0 then .gate 0 else .gate 1⟩
  let g3 : Line (fullSignature 2 Bool) 2 3 :=
    ⟨.fn fun t => t 0 && !t 1, fun i => if i.val = 0 then .gate 0 else .gate 1⟩
  let C : Circuit (fullSignature 2 Bool) 2 1 :=
    ⟨.gate (.gate (.gate (.gate .empty g0) g1) g2) g3, fun _ => .gate 3⟩
  let ℓ : Wire 2 C.size → ℕ
    | .input _ => 0
    | .gate j => if j.val < 2 then 1 else 2
  have hstep : ∀ e ∈ wireEdges C, ℓ e.1 + 1 = ℓ e.2 := by
    intro e he
    simp only [wireEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
    obtain ⟨j, a, -, rfl⟩ := he
    fin_cases j <;> fin_cases a <;> rfl
  have hvsp : IsValiantSPCircuit C :=
    ⟨ℓ, fun e he => by
      have := hstep e he
      omega,
      fun e₁ he₁ e₂ he₂ => by
        have := hstep e₁ he₁
        have := hstep e₂ he₂
        omega⟩
  have hfan : C.FanInAtMost 2 :=
    Program.fanInAtMost_iff.mpr fun j => by cases (C.program.lines j).op <;> simp [fullSignature]
  obtain ⟨Cut, hCut, hres, hchk⟩ :=
    exists_circuit_valiantSP_separator C (r := 2) (by decide) hfan hvsp (k := 3) (by decide)
  exact ⟨C, rfl, hvsp, Cut, by simpa [C] using hCut, hres, hchk⟩

/-- Negative witness: a 4-gate circuit in `fullSignature 2 Bool` containing the directed path
`g0 → g1 → g2 → g3` together with the crossing chords `g0 → g2` and `g1 → g3` admits no Valiant
series-parallel labeling (even though its undirected `gateGraph` is the diamond graph `K_4 - e`,
which is Duffin two-terminal series-parallel). -/
private example :
    ∃ C : Circuit (fullSignature 2 Bool) 1 1, C.size = 4 ∧ ¬ IsValiantSPCircuit C := by
  let g0 : Line (fullSignature 2 Bool) 1 0 := ⟨.fn fun t => t 0, fun _ => .input 0⟩
  let g1 : Line (fullSignature 2 Bool) 1 1 := ⟨.fn fun t => t 0, fun _ => .gate 0⟩
  let g2 : Line (fullSignature 2 Bool) 1 2 :=
    ⟨.fn fun t => t 0 && t 1, fun i => if i.val = 0 then .gate 0 else .gate 1⟩
  let g3 : Line (fullSignature 2 Bool) 1 3 :=
    ⟨.fn fun t => t 0 && t 1, fun i => if i.val = 0 then .gate 1 else .gate 2⟩
  let C : Circuit (fullSignature 2 Bool) 1 1 :=
    ⟨.gate (.gate (.gate (.gate .empty g0) g1) g2) g3, fun _ => .gate 3⟩
  refine ⟨C, rfl, fun ⟨ℓ, hℓ⟩ => ?_⟩
  have hedge (j : Fin C.size) (a : Fin ((fullSignature 2 Bool).Arity (C.program.lines j).op)) :
      ((C.program.lines j).wires a, Wire.gate j) ∈ wireEdges C :=
    Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩⟩
  have h01 : ℓ (.gate 0) < ℓ (.gate 1) := hℓ.1 _ (hedge 1 ⟨0, by decide⟩)
  have h12 : ℓ (.gate 1) < ℓ (.gate 2) := hℓ.1 _ (hedge 2 ⟨1, by decide⟩)
  have h23 : ℓ (.gate 2) < ℓ (.gate 3) := hℓ.1 _ (hedge 3 ⟨1, by decide⟩)
  exact hℓ.2 _ (hedge 2 ⟨0, by decide⟩) _ (hedge 3 ⟨0, by decide⟩) ⟨h01, h12, h23⟩

/-- Non-vacuity witness: the input-reading language `{x : List Bool | x.getD 0 false = true}`
belongs to `ValiantSPLinearSize (fullInterpretation (k := 2))`. -/
private example :
    {x : List Bool | x.getD 0 false = true} ∈
      ValiantSPLinearSize (fullInterpretation (k := 2)) := by
  classical
  refine ⟨1, fun n => ?_⟩
  cases n with
  | zero =>
    let C : Circuit (fullSignature 2 Bool) 0 1 :=
      ⟨.gate .empty ⟨.con false, Fin.elim0⟩, fun _ => .gate 0⟩
    have hvsp : IsValiantSPCircuit C :=
      ⟨fun _ => 0, fun e he => by
        simp only [wireEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
        obtain ⟨j, a, -, _⟩ := he
        fin_cases j
        exact Fin.elim0 a,
        fun e he => by
        simp only [wireEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
        obtain ⟨j, a, -, _⟩ := he
        fin_cases j
        exact Fin.elim0 a⟩
    refine ⟨C, fun x => ?_, le_rfl, hvsp⟩
    ext i
    fin_cases i
    change (Program.empty.gate _).eval fullInterpretation x (Fin.last 0) = _
    rw [Program.eval_gate_last]
    refine (decide_eq_false ?_).symm
    change (List.ofFn x).getD 0 false ≠ true
    simp [List.getD]
  | succ m =>
    let C : Circuit (fullSignature 2 Bool) (m + 1) 1 :=
      ⟨.gate .empty ⟨.fn fun t => t 0, fun _ => .input 0⟩, fun _ => .gate 0⟩
    let ℓ : Wire (m + 1) C.size → ℕ
      | .input _ => 0
      | .gate _ => 1
    have hstep : ∀ e ∈ wireEdges C, ℓ e.1 + 1 = ℓ e.2 := by
      intro e he
      simp only [wireEdges, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
      obtain ⟨j, a, -, rfl⟩ := he
      fin_cases j
      rfl
    have hvsp : IsValiantSPCircuit C :=
      ⟨ℓ, fun e he => by
        have := hstep e he
        omega,
        fun e₁ he₁ e₂ he₂ => by
          have := hstep e₁ he₁
          have := hstep e₂ he₂
          omega⟩
    refine ⟨C, fun x => ?_, by
      change 1 ≤ 1 * (m + 1 + 1)
      omega, hvsp⟩
    ext i
    fin_cases i
    change (Program.empty.gate _).eval fullInterpretation x (Fin.last 0) = _
    rw [Program.eval_gate_last]
    change x 0 = single (Language.slice {x | x.getD 0 false = true} (m + 1)) x 0
    cases hx : x 0
    · refine (decide_eq_false ?_).symm
      change (List.ofFn x).getD 0 false ≠ true
      simp [List.getD_eq_getElem?_getD, hx]
    · refine (decide_eq_true ?_).symm
      change (List.ofFn x).getD 0 false = true
      simp [List.getD_eq_getElem?_getD, hx]

end Cslib.Circuits
