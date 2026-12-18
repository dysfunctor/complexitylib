/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.UniformDepth
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.LogSpace
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Simps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.MapRange
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.CircuitBound
import CslibFrontier.Tactic.LogSpace

/-!
# Logspace-uniform `AC⁰` DNF circuit builders

This module provides a reusable 3-layer unbounded-fan-in DNF circuit builder for
`Cslib.Circuits.Boolean.LogspaceUniformAC 0`, together with unified prefix-query specializations
for languages encoded over `encProd encUnary encBits` and `encProd encUnary encUnary`.

A depth-3 circuit `Unbounded.dnfCircuit M active lits N` negates all `N` inputs in a shared first
layer (`N` gates), evaluates `M` unbounded-fan-in conjunction clauses (or constant `false` when
inactive) in a second layer (`M` gates), and combines them with a single `M`-ary disjunction gate.
Because the input/negation layer has `N` inputs, `N` gates, and outputs `[0, …, 2N - 1]`, composing
the upper layers onto it requires no wire renumbering (`code_dnfCircuit`).

## Main definitions

* `Cslib.Circuits.Boolean.Unbounded.dnfClauseRow`: raw serialized gate for one DNF clause.
* `Cslib.Circuits.Boolean.Unbounded.dnfCircuit`: depth-3 unbounded-fan-in DNF circuit family.

## Main results

* `Cslib.Circuits.Boolean.Unbounded.eval_dnfCircuit_eq_true_iff`,
  `Cslib.Circuits.Boolean.Unbounded.depth_dnfCircuit_le`,
  `Cslib.Circuits.Boolean.Unbounded.code_dnfCircuit`: semantics, depth `≤ 3`, and exact code.
* `Cslib.Circuits.Boolean.mem_LogspaceUniformAC_zero_of_dnf`: logspace-uniform `AC⁰` membership
  for any fixed-clause-count logspace-uniform DNF family.
* `Cslib.Circuits.Boolean.mem_LogspaceUniformAC_zero_of_dnf_range`: generalization to
  logspace-computable variable clause counts `M N`.
* `Cslib.Circuits.Boolean.mem_LogspaceUniformAC_zero_prefixBits`,
  `Cslib.Circuits.Boolean.mem_LogspaceUniformAC_zero_prefixUnary`,
  `Cslib.Circuits.Boolean.mem_LogspaceUniformAC_zero_unaryQuery`: `LogspaceUniformAC 0`
  membership for bounded-index prefix query languages and unbounded unary pair queries.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib Cslib.Circuits Turing.MultiTapeTM

namespace Unbounded

/-- Layer 1 of `dnfCircuit`: passes all `N` inputs through alongside their `N` negations, using
`N` gates so wire `i` holds `x i` and wire `N + i` holds `!x i`. -/
private def negLayer (N : ℕ) : Circuit signature N (N + N) :=
  (Circuit.wiring signature id).append (Circuit.pi fun i : Fin N => Circuit.oneGate .not fun _ => i)

private theorem eval_negLayer_left (N : ℕ) (x : BitString N) (i : Fin N) :
    (negLayer N).eval interpretation x (Fin.castAdd N i) = x i := by
  simp [negLayer, circuit_simps]

private theorem eval_negLayer_right (N : ℕ) (x : BitString N) (i : Fin N) :
    (negLayer N).eval interpretation x (Fin.natAdd N i) = !x i := by
  rw [negLayer, Circuit.eval_append, Fin.append_right]
  simp [circuit_simps]

private theorem code_negLayer (N : ℕ) :
    (negLayer N).code =
      (List.ofFn fun i : Fin N => (Op.not, [i.val]),
        (List.ofFn fun i : Fin N => i.val) ++ (List.ofFn fun i : Fin N => N + i.val)) := by
  have hs : Circuit.shiftCodeWire N 0 = id := funext fun w => by
    simp [Circuit.shiftCodeWire]
  rw [negLayer, Circuit.code_append, Circuit.code_wiring, Circuit.code_pi_oneGate]
  simp only [Circuit.appendCode, hs, List.nil_append, List.map_id, List.map_ofFn,
    Function.comp_def, id_eq, List.length_nil]
  rfl

private theorem compCodeWire_negLayer (N w : ℕ) :
    Circuit.compCodeWire N (negLayer N).code w = w := by
  rw [Circuit.compCodeWire, code_negLayer]
  simp only [List.length_append, List.length_ofFn]
  by_cases h1 : w < N
  · rw [ite_eq_left (by omega : w < N + N), List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [h1]), List.getElem?_ofFn, dite_eq_left h1]
    rfl
  · by_cases h2 : w < N + N
    · rw [ite_eq_left h2, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp; omega), List.length_ofFn, List.getElem?_ofFn,
        dite_eq_left (by omega)]
      change N + (w - N) = w
      omega
    · rw [ite_eq_right h2]
      omega

/-- One clause gate on `N + N` literal wires (inputs followed by their negations). -/
private def clauseGate {N : ℕ} (act : Bool) (l : List (Fin N × Bool)) :
    Circuit signature (N + N) 1 :=
  if act then
    Circuit.oneGate (.and l.length) fun k =>
      if (l[k]).2 then Fin.castAdd N (l[k]).1 else Fin.natAdd N (l[k]).1
  else
    Circuit.oneGate (.or 0) Fin.elim0

/-- Serialized gate row for a single DNF clause on `N` inputs. -/
@[expose] def dnfClauseRow {N : ℕ} (act : Bool) (l : List (Fin N × Bool)) : Op × List ℕ :=
  if act then
    (.and l.length, l.map fun p => if p.2 then p.1.val else N + p.1.val)
  else
    (.or 0, [])

private theorem code_clauseGate {N : ℕ} (act : Bool) (l : List (Fin N × Bool)) :
    (clauseGate act l).code = ([dnfClauseRow act l], [N + N]) := by
  cases act with
  | false =>
    simp [clauseGate, dnfClauseRow, Circuit.code_oneGate]
  | true =>
    simp only [clauseGate, dnfClauseRow, ↓reduceIte, Circuit.code_oneGate, Prod.mk.injEq,
      List.cons.injEq, and_true, true_and]
    refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
    have hk : k < l.length := by simpa using hk₂
    simp only [List.getElem_ofFn, List.getElem_map]
    cases (l[k]'hk).2 <;> simp [Nat.add_comm]

/-- Depth-3 unbounded-fan-in DNF circuit with `M` clauses on `N` Boolean inputs. -/
def dnfCircuit (M : ℕ) (active : Fin M → ℕ → Bool)
    (lits : Fin M → (N : ℕ) → List (Fin N × Bool)) (N : ℕ) : Circuit signature N 1 :=
  ((Circuit.oneGate (Op.or M) (id : Fin M → Fin M)).comp
    (Circuit.pi fun j : Fin M => clauseGate (active j N) (lits j N))).comp (negLayer N)

/-- `dnfCircuit` evaluates to `true` iff some active clause has all its literals satisfied. -/
theorem eval_dnfCircuit_eq_true_iff (M : ℕ) (active : Fin M → ℕ → Bool)
    (lits : Fin M → (N : ℕ) → List (Fin N × Bool)) (N : ℕ) (x : BitString N) :
    (dnfCircuit M active lits N).eval interpretation x 0 = true ↔
      ∃ j : Fin M, active j N = true ∧ ∀ p ∈ lits j N, x p.1 = p.2 := by
  simp only [dnfCircuit, circuit_simps, id_eq, interpretation_or, decide_eq_true_eq]
  refine exists_congr fun j => ?_
  cases hact : active j N with
  | false => simp [clauseGate]
  | true =>
    simp only [clauseGate, ↓reduceIte, Circuit.eval_oneGate, interpretation_and,
      decide_eq_true_eq, true_and]
    refine ⟨fun h p hp => ?_, fun h k => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      have hk' := h ⟨k, hk⟩
      cases hb : ((lits j N)[k]'hk).2 <;>
        simp only [Fin.getElem_fin, hb, Bool.false_eq_true, ↓reduceIte,
          eval_negLayer_left, eval_negLayer_right, Bool.not_eq_true'] at hk' <;>
        exact hk'
    · have hk := h (lits j N)[k.val] (List.getElem_mem k.isLt)
      cases hb : (lits j N)[k.val].2
      · simp only [Bool.false_eq_true, ↓reduceIte, eval_negLayer_right]
        simp [hk, hb]
      · simp only [↓reduceIte, eval_negLayer_left]
        exact hk.trans hb

/-- Every `dnfCircuit` has depth at most `3`. -/
theorem depth_dnfCircuit_le (M : ℕ) (active : Fin M → ℕ → Bool)
    (lits : Fin M → (N : ℕ) → List (Fin N × Bool)) (N : ℕ) :
    (dnfCircuit M active lits N).depth ≤ 3 := by
  circuit_bound [dnfCircuit, negLayer, clauseGate]

/-- Exact serialized gate list and output wire of `dnfCircuit`. -/
theorem code_dnfCircuit (M : ℕ) (active : Fin M → ℕ → Bool)
    (lits : Fin M → (N : ℕ) → List (Fin N × Bool)) (N : ℕ) :
    (dnfCircuit M active lits N).code =
      (((List.ofFn fun i : Fin N => (Op.not, [i.val])) ++
          (List.ofFn fun j : Fin M => dnfClauseRow (active j N) (lits j N))) ++
          [(Op.or M, List.ofFn fun j : Fin M => N + N + j.val)],
        [N + N + M]) := by
  rw [dnfCircuit, Circuit.code_comp, Circuit.compCode]
  have hid : Circuit.compCodeWire N (negLayer N).code = id := funext (compCodeWire_negLayer N)
  rw [hid, Circuit.code_comp, Circuit.compCode, Circuit.code_oneGate,
    Circuit.code_pi_singleton _ (fun j => dnfClauseRow (active j N) (lits j N))
      (fun j => code_clauseGate _ _), code_negLayer]
  have hcw (j : Fin M) :
      Circuit.compCodeWire (N + N)
        (List.ofFn fun j : Fin M => dnfClauseRow (active j N) (lits j N),
          (List.range M).map (N + N + ·)) j.val = N + N + j.val := by
    simp [Circuit.compCodeWire, List.getD_eq_getElem?_getD, j.isLt]
  have hcwM :
      Circuit.compCodeWire (N + N)
        (List.ofFn fun j : Fin M => dnfClauseRow (active j N) (lits j N),
          (List.range M).map (N + N + ·)) M = N + N + M := by
    simp [Circuit.compCodeWire]
  simp only [List.map_id, List.map_cons, List.map_nil, List.map_ofFn, Function.comp_def,
    List.append_assoc, Prod.mk.injEq, List.cons.injEq, and_true]
  refine ⟨?_, hcwM⟩
  simp only [List.map_id', List.map_append, List.map_cons, List.map_nil,
    List.append_cancel_left_eq, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
  exact congrArg List.ofFn (funext hcw)

end Unbounded

/-- Logspace computability of a fixed-length list of logspace-computable entries. -/
theorem computableInLogSpace_listOfFn {β : Type} {enc : β ↪ List Bool} :
    ∀ {k : ℕ} (f : Fin k → ℕ → β),
      (∀ i : Fin k, ComputableInLogSpace (f i) encUnary enc) →
      ComputableInLogSpace (fun n => List.ofFn fun i : Fin k => f i n) encUnary (encList enc)
  | 0, _, _ => by
    have hconst : ComputableInLogSpace (fun _ : ℕ => ([] : List β)) encUnary (encList enc) :=
      ComputableInLogSpace.const ([] : List β)
    simpa only [List.ofFn_zero] using hconst
  | _ + 1, f, hf =>
    (ComputableInLogSpace.listCons (hf 0)
      (computableInLogSpace_listOfFn (fun i => f i.succ) fun i => hf i.succ)).congr_fun
      fun _ => List.ofFn_succ

private theorem computableInLogSpace_dnfOrRow (M : ℕ → ℕ)
    (hM : ComputableInLogSpace M encUnary encUnary) :
    ComputableInLogSpace
      (fun N => [(Unbounded.Op.or (M N), List.ofFn fun j : Fin (M N) => N + N + j.val)])
      encUnary (encList (Circuit.encGate Unbounded.encOp)) := by
  have horWires : ComputableInLogSpace (fun N => List.ofFn fun j : Fin (M N) => N + N + j.val)
      encUnary (encList encNat) :=
    (ComputableInLogSpace.map_range hM (ComputableInLogSpace.unaryToBinary (by
      have h : ComputableInLogSpace (fun p : ℕ × ℕ => p.1 + p.1 + p.2)
          (encProd encUnary encUnary) encUnary := by logspace
      exact h))).congr_fun fun _ => by rw [List.map_range_eq_ofFn]
  have horOp : ComputableInLogSpace (fun N => Unbounded.Op.or (M N)) encUnary Unbounded.encOp :=
    (show ComputableInLogSpace (fun N : ℕ => 2 * M N + 2) encUnary encUnary by logspace).congr
      fun _ => rfl
  exact ComputableInLogSpace.listSingleton.comp (ComputableInLogSpace.pair horOp horWires)

/-- **Logspace-uniform `AC⁰` membership via fixed-clause DNF**: any language whose length-`N`
slices match a finite-indexed `Unbounded.dnfCircuit` with logspace-computable clause rows
lies in `LogspaceUniformAC 0`. -/
theorem mem_LogspaceUniformAC_zero_of_dnf {ι : Type} [Finite ι] (L : Language Bool)
    (active : ι → ℕ → Bool) (lits : ι → (N : ℕ) → List (Fin N × Bool))
    (hcode : ∀ j : ι,
      ComputableInLogSpace (fun N => Unbounded.dnfClauseRow (active j N) (lits j N))
        encUnary (Circuit.encGate Unbounded.encOp))
    (heval : ∀ (N : ℕ) (x : BitString N),
      (∃ j : ι, active j N = true ∧ ∀ p ∈ lits j N, x p.1 = p.2) ↔ List.ofFn x ∈ L) :
    L ∈ LogspaceUniformAC 0 := by
  have := Fintype.ofFinite ι
  let M := Fintype.card ι
  let e : ι ≃ Fin M := Fintype.equivFin ι
  let act' (j : Fin M) := active (e.symm j)
  let lits' (j : Fin M) := lits (e.symm j)
  have hclauses := computableInLogSpace_listOfFn _ fun j => hcode (e.symm j)
  have hout : ComputableInLogSpace (fun N => [N + N + M]) encUnary (encList encNat) :=
    ComputableInLogSpace.listSingleton.comp (ComputableInLogSpace.unaryToBinary (by
      have h : ComputableInLogSpace (fun N : ℕ => N + N + M) encUnary encUnary := by logspace
      exact h))
  have hunif : Circuit.IsLogspaceUniform Unbounded.encOp (Unbounded.dnfCircuit M act' lits') :=
    (ComputableInLogSpace.pair (ComputableInLogSpace.id (encIn := encUnary))
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.listAppend
          (ComputableInLogSpace.listAppend Unbounded.computableInLogSpace_inputNegations hclauses)
          (computableInLogSpace_dnfOrRow (fun _ => M) (ComputableInLogSpace.const M)))
        hout)).congr fun N => by rw [Circuit.encCircuit_apply, Unbounded.code_dnfCircuit]
  refine ⟨Unbounded.dnfCircuit M act' lits', hunif, 3, fun N => ⟨?_, ?_⟩⟩
  · refine Circuit.computes_single_iff.mpr fun x => ?_
    rw [Bool.eq_iff_iff, Unbounded.eval_dnfCircuit_eq_true_iff, Language.slice_eq_true_iff,
      ← heval N x]
    exact ⟨fun ⟨j, h⟩ => ⟨e.symm j, h⟩, fun ⟨j, h⟩ => ⟨e j, by simpa [act', lits'] using h⟩⟩
  · simpa using Unbounded.depth_dnfCircuit_le M act' lits' N

/-- **Logspace-uniform `AC⁰` membership via input-length-dependent DNF**: generalization of
`mem_LogspaceUniformAC_zero_of_dnf` where the clause count `M N` grows logspace-computably
with the input length `N`. -/
theorem mem_LogspaceUniformAC_zero_of_dnf_range (L : Language Bool) (M : ℕ → ℕ)
    (active : ℕ → ℕ → Bool) (lits : (N : ℕ) → ℕ → List (Fin N × Bool))
    (hM : ComputableInLogSpace M encUnary encUnary)
    (hcode : ComputableInLogSpace
      (fun p : ℕ × ℕ => Unbounded.dnfClauseRow (active p.1 p.2) (lits p.1 p.2))
      (encProd encUnary encUnary) (Circuit.encGate Unbounded.encOp))
    (heval : ∀ (N : ℕ) (x : BitString N),
      (∃ j < M N, active N j = true ∧ ∀ p ∈ lits N j, x p.1 = p.2) ↔ List.ofFn x ∈ L) :
    L ∈ LogspaceUniformAC 0 := by
  let act' (N : ℕ) (j : Fin (M N)) (_ : ℕ) : Bool := active N j.val
  let lits' (N : ℕ) (j : Fin (M N)) (N' : ℕ) : List (Fin N' × Bool) :=
    if h : N' = N then (lits N j.val).map fun p => (Fin.cast h.symm p.1, p.2) else []
  let C (N : ℕ) : Circuit Unbounded.signature N 1 :=
    Unbounded.dnfCircuit (M N) (act' N) (lits' N) N
  have hclauses : ComputableInLogSpace
      (fun N => List.ofFn fun j : Fin (M N) =>
        Unbounded.dnfClauseRow (act' N j N) (lits' N j N))
      encUnary (encList (Circuit.encGate Unbounded.encOp)) :=
    (ComputableInLogSpace.map_range hM hcode).congr_fun fun N => by
      simp [List.map_range_eq_ofFn, act', lits']
  have hout : ComputableInLogSpace (fun N => [N + N + M N]) encUnary (encList encNat) :=
    ComputableInLogSpace.listSingleton.comp (ComputableInLogSpace.unaryToBinary (by
      have h : ComputableInLogSpace (fun N : ℕ => N + N + M N) encUnary encUnary := by logspace
      exact h))
  have hunif : Circuit.IsLogspaceUniform Unbounded.encOp C :=
    (ComputableInLogSpace.pair (ComputableInLogSpace.id (encIn := encUnary))
      (ComputableInLogSpace.pair
        (ComputableInLogSpace.listAppend
          (ComputableInLogSpace.listAppend Unbounded.computableInLogSpace_inputNegations hclauses)
          (computableInLogSpace_dnfOrRow M hM))
        hout)).congr fun N => by rw [Circuit.encCircuit_apply, Unbounded.code_dnfCircuit]
  refine ⟨C, hunif, 3, fun N => ⟨?_, ?_⟩⟩
  · refine Circuit.computes_single_iff.mpr fun x => ?_
    rw [Bool.eq_iff_iff, Unbounded.eval_dnfCircuit_eq_true_iff, Language.slice_eq_true_iff,
      ← heval N x]
    constructor
    · rintro ⟨j, hj, hall⟩
      refine ⟨j.val, j.isLt, hj, fun p hp => ?_⟩
      exact hall (Fin.cast rfl p.1, p.2) (by
        simp only [lits', ↓reduceDIte, List.mem_map]
        exact ⟨p, hp, rfl⟩)
    · rintro ⟨j, hj, hact, hall⟩
      refine ⟨⟨j, hj⟩, hact, fun p hp => ?_⟩
      simp only [lits', ↓reduceDIte, List.mem_map] at hp
      obtain ⟨q, hq, hpeq⟩ := hp
      rw [← hpeq]
      exact hall q hq
  · simpa using Unbounded.depth_dnfCircuit_le (M N) (act' N) (lits' N) N

/-! ### Prefix-bounded query languages over `encProd encUnary` -/

private theorem delimit_encUnary (j : ℕ) :
    delimit (encUnary j) = List.replicate (2 * j) true ++ [false] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [encUnary_apply, List.replicate_succ, delimit_cons, ← encUnary_apply, ih,
      show 2 * (j + 1) = (2 * j + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
    rfl

/-- Characterization of bitstrings encoding a pair `(j, w)` under `encProd encUnary encBits`. -/
theorem ofFn_eq_encProd_encUnary_encBits_iff {N : ℕ} (x : BitString N) (j : ℕ)
    (w : List Bool) :
    List.ofFn x = encProd encUnary encBits (j, w) ↔
      ∃ hlen : 2 * j < N, (∀ r : Fin N, r.val < 2 * j → x r = true) ∧
        x ⟨2 * j, hlen⟩ = false ∧ w = (List.ofFn x).drop (2 * j + 1) := by
  rw [encProd_apply, encBits_apply, delimit_encUnary]
  constructor
  · intro heq
    have hlen : 2 * j < N := by
      have := congrArg List.length heq
      simp only [List.length_ofFn, List.length_append, List.length_replicate,
        List.length_singleton] at this
      omega
    refine ⟨hlen, fun r hr => ?_, ?_, ?_⟩
    · have hg := congrArg (fun l : List Bool => l[r.val]?) heq
      rw [List.getElem?_ofFn, dite_eq_left r.isLt, List.append_assoc,
        List.getElem?_append_left (by simp [hr])] at hg
      simpa [hr] using hg
    · have hg := congrArg (fun l : List Bool => l[2 * j]?) heq
      rw [List.getElem?_ofFn, dite_eq_left hlen, List.append_assoc,
        List.getElem?_append_right (by simp)] at hg
      simpa using hg
    · have hd := congrArg (List.drop (2 * j + 1)) heq
      have hnil : (List.replicate (2 * j) true ++ [false]).drop (2 * j + 1) = [] :=
        List.drop_eq_nil_of_le (by simp)
      rw [List.drop_append, hnil] at hd
      simpa using hd.symm
  · rintro ⟨hlen, hones, hzero, rfl⟩
    rw [List.append_assoc, List.singleton_append]
    refine List.ext_getElem (by simp; omega) fun r hr₁ hr₂ => ?_
    simp only [List.length_ofFn] at hr₁
    by_cases hlt : r < 2 * j
    · rw [List.getElem_ofFn, List.getElem_append_left (by simpa using hlt)]
      simpa using hones ⟨r, hr₁⟩ hlt
    · by_cases heq : r = 2 * j
      · subst heq
        rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
        simpa using hzero
      · have hge : 2 * j ≤ r := by omega
        have hpos : r - 2 * j = (r - (2 * j + 1)) + 1 := by omega
        have hadd : 2 * j + 1 + (r - (2 * j + 1)) = r := by omega
        simp [List.getElem_append_right, hge, hpos, hadd]

/-- Logspace computability of a fixed-length DNF clause row whose activation predicate is
logspace-computable and whose literals are fixed signs on the first `L` input wires. -/
theorem computableInLogSpace_fixedDNFClause (L : ℕ) (cond : ℕ → Bool)
    (hcond : ComputableInLogSpace cond encUnary encBool) (sign : Fin L → Bool)
    (lits : (N : ℕ) → List (Fin N × Bool))
    (hlits : ∀ N, cond N = true →
      (lits N).length = L ∧
        (lits N).map (fun p => if p.2 then p.1.val else N + p.1.val) =
          List.ofFn fun r : Fin L => if sign r then r.val else N + r.val) :
    ComputableInLogSpace (fun N => Unbounded.dnfClauseRow (cond N) (lits N))
      encUnary (Circuit.encGate Unbounded.encOp) := by
  have hwires : ComputableInLogSpace
      (fun N : ℕ => List.ofFn fun r : Fin L => if sign r then r.val else N + r.val)
      encUnary (encList encNat) :=
    computableInLogSpace_listOfFn _ fun r => by
      cases sign r
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ComputableInLogSpace.unaryToBinary (by
          have h : ComputableInLogSpace (fun N : ℕ => N + r.val) encUnary encUnary := by logspace
          exact h)
      · simpa using ComputableInLogSpace.const r.val
  refine (ComputableInLogSpace.ite hcond
    (ComputableInLogSpace.pair (ComputableInLogSpace.const (Unbounded.Op.and L)) hwires)
    (ComputableInLogSpace.const (Unbounded.Op.or 0, ([] : List ℕ)))).congr_fun fun N => ?_
  cases hc : cond N with
  | false => simp [Unbounded.dnfClauseRow]
  | true =>
    obtain ⟨hlen, hmap⟩ := hlits N hc
    simp [Unbounded.dnfClauseRow, hlen, hmap]

private def prefixBitsLen (j : ℕ) (ob : Option Bool) : ℕ :=
  if ob.isSome then 2 * j + 2 else 2 * j + 1

private def prefixBitsSign (j : ℕ) (ob : Option Bool) (r : ℕ) : Bool :=
  if r < 2 * j then true else if r = 2 * j then false else ob.getD false

private def prefixBitsAct {M : ℕ} (P : Fin M → Option Bool → Bool)
    (p : Fin M × Option Bool) (N : ℕ) : Bool :=
  P p.1 p.2 && if p.2.isSome then decide (2 * p.1.val + 1 < N) else decide (N = 2 * p.1.val + 1)

private def prefixBitsLits {M : ℕ} (p : Fin M × Option Bool) (N : ℕ) : List (Fin N × Bool) :=
  if h : prefixBitsLen p.1.val p.2 ≤ N then
    List.ofFn fun r : Fin (prefixBitsLen p.1.val p.2) =>
      (⟨r.val, by omega⟩, prefixBitsSign p.1.val p.2 r.val)
  else []

/-- Any language of pairs `encProd encUnary encBits (j, x)` constrained by a bounded index `j < M`
and the optional first bit `x.head?` belongs to `LogspaceUniformAC 0`. -/
theorem mem_LogspaceUniformAC_zero_prefixBits (M : ℕ) (P : Fin M → Option Bool → Bool) :
    ({w : List Bool | ∃ (j : Fin M) (x : List Bool),
      w = encProd encUnary encBits (j.val, x) ∧ P j x.head? = true} : Language Bool) ∈
      LogspaceUniformAC 0 := by
  have hact_le (j : Fin M) (ob : Option Bool) (N : ℕ) (hc : prefixBitsAct P (j, ob) N = true) :
      prefixBitsLen j.val ob ≤ N := by
    cases ob <;> simp [prefixBitsAct, prefixBitsLen] at hc ⊢ <;> omega
  refine mem_LogspaceUniformAC_zero_of_dnf (ι := Fin M × Option Bool) _ (prefixBitsAct P)
    prefixBitsLits (fun ⟨j, ob⟩ => ?_) (fun N x => ?_)
  · refine computableInLogSpace_fixedDNFClause (prefixBitsLen j.val ob) (prefixBitsAct P (j, ob))
      ((ComputableInLogSpace.bool_and (ComputableInLogSpace.const (P j ob)) (by
        cases ob <;> dsimp [Option.isSome] <;> logspace)).congr_fun fun _ => rfl)
      (fun r => prefixBitsSign j.val ob r.val) (prefixBitsLits (j, ob)) fun N hc => ?_
    simp only [prefixBitsLits, hact_le j ob N hc, ↓reduceDIte, List.length_ofFn, List.map_ofFn,
      true_and]
    exact congrArg List.ofFn (funext fun _ => by simp)
  · constructor
    · rintro ⟨⟨j, ob⟩, hc, hall⟩
      have hle := hact_le j ob N hc
      have h2j : 2 * j.val < prefixBitsLen j.val ob := by cases ob <;> simp [prefixBitsLen]
      simp only [prefixBitsLits, hle, ↓reduceDIte, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff] at hall
      refine ⟨j, (List.ofFn x).drop (2 * j.val + 1),
        (ofFn_eq_encProd_encUnary_encBits_iff x j.val _).mpr
          ⟨by omega, fun r hr => by simpa [prefixBitsSign, hr] using hall ⟨r.val, by omega⟩,
           by simpa [prefixBitsSign] using hall ⟨2 * j.val, h2j⟩, rfl⟩, ?_⟩
      rw [List.head?_drop, List.getElem?_ofFn]
      cases ob with
      | none =>
        simp only [prefixBitsAct, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at hc
        simpa [show ¬ 2 * j.val + 1 < N by omega] using hc.1
      | some b =>
        simp only [prefixBitsAct, Option.isSome_some, ↓reduceIte, Bool.and_eq_true,
          decide_eq_true_eq] at hc
        simpa [hc.2, show x ⟨2 * j.val + 1, hc.2⟩ = b by
          simpa [prefixBitsSign, show ¬ 2 * j.val + 1 < 2 * j.val by omega,
            show 2 * j.val + 1 ≠ 2 * j.val by omega] using
            hall ⟨2 * j.val + 1, by simp [prefixBitsLen]⟩] using hc.1
    · rintro ⟨j, w, hxeq, hP⟩
      obtain ⟨hlen, hones, hzero, rfl⟩ := (ofFn_eq_encProd_encUnary_encBits_iff x j.val w).mp hxeq
      rw [List.head?_drop, List.getElem?_ofFn] at hP
      let ob := if h : 2 * j.val + 1 < N then some (x ⟨2 * j.val + 1, h⟩) else none
      have hle : prefixBitsLen j.val ob ≤ N := by
        by_cases h1 : 2 * j.val + 1 < N <;> simp [ob, h1, prefixBitsLen] <;> omega
      refine ⟨(j, ob), by
        rw [show prefixBitsAct P (j, ob) N = (P j ob && _) from rfl, hP, Bool.true_and]
        by_cases h1 : 2 * j.val + 1 < N
        · simp [ob, h1]
        · simp [ob, show N = 2 * j.val + 1 by omega], ?_⟩
      simp only [prefixBitsLits, hle, ↓reduceDIte, List.mem_ofFn, forall_exists_index,
        forall_apply_eq_imp_iff]
      intro r
      by_cases hr1 : r.val < 2 * j.val
      · simp [prefixBitsSign, hr1, hones ⟨r.val, by omega⟩ hr1]
      · by_cases hr2 : r.val = 2 * j.val
        · simp [prefixBitsSign, hr2, hzero]
        · have h1 : 2 * j.val + 1 < N ∧ r.val = 2 * j.val + 1 := by
            have := r.isLt
            by_cases h : 2 * j.val + 1 < N <;> simp [ob, h, prefixBitsLen] at this <;> omega
          simp [prefixBitsSign, hr1, hr2, ob, h1.1,
            show (⟨r.val, by omega⟩ : Fin N) = ⟨2 * j.val + 1, h1.1⟩ from Fin.ext h1.2]

private theorem unaryQuery_dnf_iff (P : ℕ → ℕ → Bool) (N : ℕ) (x : BitString N) :
    (∃ j < N, (P j (N - (2 * j + 1)) && decide (2 * j < N)) = true ∧
      ∀ p ∈ List.ofFn fun r : Fin N => (r, decide (r.val ≠ 2 * j)), x p.1 = p.2) ↔
      ∃ j m : ℕ, List.ofFn x = encProd encUnary encUnary (j, m) ∧ P j m = true := by
  constructor
  · rintro ⟨j, _, hc, hall⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff] at hall
    refine ⟨j, N - (2 * j + 1), (ofFn_eq_encProd_encUnary_encBits_iff x j _).mpr
      ⟨hc.2, fun r hr => by simpa [show r.val ≠ 2 * j by omega] using hall r,
       by simpa using hall ⟨2 * j, hc.2⟩, ?_⟩, hc.1⟩
    refine List.ext_getElem (by simp) fun r _ hr₂ => ?_
    simpa [encUnary_apply, show 2 * j + 1 + r ≠ 2 * j by omega] using
      (hall ⟨2 * j + 1 + r, by simp at hr₂; omega⟩).symm
  · rintro ⟨j, m, hxeq, hP⟩
    obtain ⟨hlen, hones, hzero, hdrop⟩ :=
      (ofFn_eq_encProd_encUnary_encBits_iff x j (encUnary m)).mp hxeq
    have hm : m = N - (2 * j + 1) := by
      have := congrArg List.length hdrop; simp at this; omega
    refine ⟨j, by omega, by simp [hP, hlen, ← hm], ?_⟩
    simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
    intro r
    by_cases hlt : r.val < 2 * j
    · simp [show r.val ≠ 2 * j by omega, hones r hlt]
    · by_cases heq : r.val = 2 * j
      · simp [show r = ⟨2 * j, hlen⟩ from Fin.ext heq, hzero]
      · have hrk : r.val - (2 * j + 1) < m := by
          have := congrArg List.length hdrop; simp at this; omega
        have hg := congrArg (fun l : List Bool => l[r.val - (2 * j + 1)]?) hdrop
        rw [encUnary_apply, List.getElem?_replicate, ite_eq_left hrk, List.getElem?_drop,
          show 2 * j + 1 + (r.val - (2 * j + 1)) = r.val by omega,
          List.getElem?_ofFn, dite_eq_left r.isLt, Option.some.injEq] at hg
        simp [heq, hg.symm]

/-- Any language of pairs `encProd encUnary encUnary (j, m)` decided by a logspace-computable
predicate `P j m` on unary inputs belongs to `LogspaceUniformAC 0`. -/
theorem mem_LogspaceUniformAC_zero_unaryQuery (P : ℕ → ℕ → Bool)
    (hP : ComputableInLogSpace (fun p : ℕ × ℕ => P p.1 p.2)
      (encProd encUnary encUnary) encBool) :
    ({w : List Bool | ∃ (j m : ℕ),
      w = encProd encUnary encUnary (j, m) ∧ P j m = true} : Language Bool) ∈
      LogspaceUniformAC 0 := by
  let active (N j : ℕ) : Bool := P j (N - (2 * j + 1)) && decide (2 * j < N)
  let lits (N j : ℕ) : List (Fin N × Bool) :=
    List.ofFn fun r : Fin N => (r, decide (r.val ≠ 2 * j))
  refine mem_LogspaceUniformAC_zero_of_dnf_range _ id active lits .id ?_
    (fun N x => unaryQuery_dnf_iff P N x)
  have hsub : ComputableInLogSpace (fun p : ℕ × ℕ => p.1 - (2 * p.2 + 1))
      (encProd encUnary encUnary) encUnary := by logspace
  have hp : ComputableInLogSpace (fun p : ℕ × ℕ => P p.2 (p.1 - (2 * p.2 + 1)))
      (encProd encUnary encUnary) encBool :=
    hP.comp (ComputableInLogSpace.pair (ComputableInLogSpace.snd encUnary encUnary) hsub)
  have hlt : ComputableInLogSpace (fun p : ℕ × ℕ => decide (2 * p.2 < p.1))
      (encProd encUnary encUnary) encBool := by logspace
  have hcond : ComputableInLogSpace (fun p : ℕ × ℕ => active p.1 p.2)
      (encProd encUnary encUnary) encBool :=
    ComputableInLogSpace.bool_and hp hlt
  have hop : ComputableInLogSpace (fun p : ℕ × ℕ => Unbounded.Op.and p.1)
      (encProd encUnary encUnary) Unbounded.encOp :=
    (show ComputableInLogSpace (fun p : ℕ × ℕ => 2 * p.1 + 1)
        (encProd encUnary encUnary) encUnary by logspace).congr fun _ => rfl
  have hbody : ComputableInLogSpace
      (fun q : (ℕ × ℕ) × ℕ => if decide (q.2 = 2 * q.1.2) then q.1.1 + q.2 else q.2)
      (encProd (encProd encUnary encUnary) encUnary) encNat :=
    ComputableInLogSpace.unaryToBinary (ComputableInLogSpace.ite (by logspace)
      (by logspace) (by logspace))
  have hwires := ComputableInLogSpace.map_range
    (ComputableInLogSpace.fst encUnary encUnary) hbody
  refine (ComputableInLogSpace.ite hcond (ComputableInLogSpace.pair hop hwires)
    (ComputableInLogSpace.const (Unbounded.Op.or 0, ([] : List ℕ)))).congr_fun fun p => ?_
  cases hc : active p.1 p.2 with
  | false => simp [Unbounded.dnfClauseRow]
  | true =>
    simp only [Unbounded.dnfClauseRow, ↓reduceIte, lits, List.length_ofFn, Prod.mk.injEq,
      true_and]
    refine List.ext_getElem (by simp) fun r hr₁ hr₂ => ?_
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_range]
    by_cases hr : r = 2 * p.2 <;> simp [hr]

private theorem computableInLogSpace_finLookup (M : ℕ) (P : Fin M → Bool) :
    ComputableInLogSpace (fun j : ℕ => if h : j < M then P ⟨j, h⟩ else false)
      encUnary encBool := by
  induction M with
  | zero =>
    exact (ComputableInLogSpace.const false :
      ComputableInLogSpace (fun _ : ℕ => false) encUnary encBool).congr_fun fun j => by
        simp
  | succ M ih =>
    have hstep := ComputableInLogSpace.ite
      (by logspace : ComputableInLogSpace (fun j : ℕ => decide (j = M)) encUnary encBool)
      (ComputableInLogSpace.const (P (Fin.last M)))
      (ih fun i => P i.castSucc)
    refine hstep.congr_fun fun j => ?_
    by_cases hjm : j = M
    · subst hjm
      simp [Fin.last]
    · by_cases hjlt : j < M
      · simp [hjm, hjlt, Nat.lt_succ_of_lt hjlt]
      · simp [hjm, hjlt, show ¬ j < M + 1 by omega]

/-- Any language of pairs `encProd encUnary encUnary (j, k)` constrained by a bounded index `j < M`
belongs to `LogspaceUniformAC 0`. -/
theorem mem_LogspaceUniformAC_zero_prefixUnary (M : ℕ) (P : Fin M → Bool) :
    ({w : List Bool | ∃ (j : Fin M) (k : ℕ),
      w = encProd encUnary encUnary (j.val, k) ∧ P j = true} : Language Bool) ∈
      LogspaceUniformAC 0 := by
  let Q : ℕ → ℕ → Bool := fun j _ => if h : j < M then P ⟨j, h⟩ else false
  have hQ : ComputableInLogSpace (fun p : ℕ × ℕ => Q p.1 p.2)
      (encProd encUnary encUnary) encBool :=
    (computableInLogSpace_finLookup M P).comp (ComputableInLogSpace.fst encUnary encUnary)
  have hlang : ({w : List Bool | ∃ (j : Fin M) (k : ℕ),
      w = encProd encUnary encUnary (j.val, k) ∧ P j = true} : Language Bool) =
      {w : List Bool | ∃ (j m : ℕ), w = encProd encUnary encUnary (j, m) ∧ Q j m = true} := by
    ext w
    constructor
    · rintro ⟨j, k, hw, hP⟩
      exact ⟨j.val, k, hw, by simp [Q, j.isLt, hP]⟩
    · rintro ⟨j, m, hw, hQ'⟩
      by_cases hj : j < M
      · exact ⟨⟨j, hj⟩, m, hw, by simpa [Q, hj] using hQ'⟩
      · simp [Q, hj] at hQ'
  rw [hlang]
  exact mem_LogspaceUniformAC_zero_unaryQuery Q hQ

end Cslib.Circuits.Boolean
