/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.USTCON
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace
import CslibFrontier.Algorithms.Reachability.Reingold
import CslibFrontier.Algorithms.Reachability.ReingoldEval
import CslibFrontier.Computability.Complexity.Problems.STCON.LogSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Context
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.StoredCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Undirected connectivity in logarithmic space

**Reingold's theorem**: deciding undirected `s`–`t` connectivity on the encodings
`Cslib.Complexity.encUSTCON` is computable in logarithmic space
(`Cslib.USTCON.computableInLogSpace_decide`) [Reingold, Theorem 4.1][Reingold2008]
[Arora and Barak, Section 21.4][AroraBarak09].

The decider is certified directly in the `Turing.MultiTapeTM.ComputableInSpaceWithOutput`
context/register
calculus:

1. the unary header fields `n`, `s`, `t` are read in binary within `O(log m)` space on encodings of
   length `m` (`Cslib.Complexity.STCONInstance.computableInLogSpace_n_unary` and
   `Turing.MultiTapeTM.ComputableInLogSpace.unaryToBinary_inSpace`), yielding `a = Nat.size n`,
   `depth a`, `walkLength a`, and the walk count `|Label| ^ walkLength a` in `O(log m)` space;
2. for a given walk index `c`, a stored-register loop
   (`Turing.MultiTapeTM.ComputableInSpaceWithOutput.loopWith_of_invariant`) walks in Reingold's
   graph
   `Cslib.Reachability.Reingold.graph I.graph a` along the base-`|Label|` digits of `c`, evaluating
   each rotation step in place via `Cslib.RotationMap.reingoldEvalStep` and reading the adjacency
   matrix from `encUSTCON I` via `Turing.MultiTapeTM.ComputableInSpaceWithOutput.budget_inputBit`;
3. `Turing.MultiTapeTM.ComputableInSpaceWithOutput.anyWith` enumerates all `|Label| ^ walkLength a`
walk
   indices within `O(log m)` space, deciding connectivity by
   `Cslib.Reachability.Reingold.reachable_iff_exists_walk_of_le_two_pow`.

Correctness is claimed only on encodings of instances; recognising which bit strings are encodings
is not formalised.

## Main results

* `Cslib.USTCON.computableInO_decide`: the decision in space `O(log n)`, with the output not
  charged to the space bound (`Turing.MultiTapeTM.ComputableInO`).
* `Cslib.USTCON.computableInLogSpace_decide`: the decision is computable in logarithmic space.

## References

* [O. Reingold, *Undirected connectivity in log-space*][Reingold2008]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

namespace Cslib.USTCON

open Turing MultiTapeTM ComputableInSpaceWithOutput Cslib.Complexity Cslib.RotationMap
open Cslib.Reachability.Reingold

noncomputable section

/-! ### Label numbering and slot rotation map -/

/-- The number of labels of Reingold's base graph, `257 ^ 8`. -/
private abbrev numLabels : ℕ := Fintype.card Label

private theorem numLabels_pos : 0 < numLabels := by
  rw [numLabels, card_label]
  positivity

/-- The label assigned to the digit `x % numLabels`. -/
private def labelOfNat (x : ℕ) : Label :=
  (Fintype.equivFin Label).symm ⟨x % numLabels, Nat.mod_lt _ numLabels_pos⟩

/-- Every sequence of `T` labels arises as the base-`numLabels` digits of a counter below
`numLabels ^ T`. -/
private theorem exists_labelOfNat_eq (T : ℕ) (k : Fin T → Label) :
    ∃ c < numLabels ^ T, (fun i : Fin T ↦ labelOfNat (c / numLabels ^ (i : ℕ))) = k := by
  induction T with
  | zero => exact ⟨0, by norm_num, funext fun i ↦ i.elim0⟩
  | succ T ih =>
    obtain ⟨c', hc', hk⟩ := ih (Fin.tail k)
    set d := (Fintype.equivFin Label (k 0) : ℕ)
    have hd : d < numLabels := (Fintype.equivFin Label (k 0)).isLt
    refine ⟨d + numLabels * c', ?_, funext fun i ↦ ?_⟩
    · calc d + numLabels * c' < numLabels + numLabels * c' := by omega
        _ = numLabels * (c' + 1) := by ring
        _ ≤ numLabels * numLabels ^ T := Nat.mul_le_mul_left _ hc'
        _ = numLabels ^ (T + 1) := (pow_succ' _ _).symm
    · refine Fin.cases ?_ (fun i ↦ ?_) i
      · simp only [Fin.val_zero, pow_zero, Nat.div_one, labelOfNat]
        have hmod : (⟨(d + numLabels * c') % numLabels, Nat.mod_lt _ numLabels_pos⟩ :
            Fin numLabels) = Fintype.equivFin Label (k 0) := by
          apply Fin.ext
          change (d + numLabels * c') % numLabels = d
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
        rw [hmod, Equiv.symm_apply_apply]
      · have hdiv : (d + numLabels * c') / numLabels = c' := by
          rw [Nat.add_mul_div_left _ _ numLabels_pos, Nat.div_eq_of_lt hd, zero_add]
        rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
        exact congrFun hk i

/-- Slot vertices `Fin n × Fin n` represented as pairs of natural numbers. -/
private def slotVal {n : ℕ} (v : Fin n × Fin n) : ℕ × ℕ :=
  ((v.1 : ℕ), (v.2 : ℕ))

/-- Rotation map of the regularized slot graph on `ℕ × ℕ`, given the adjacency bit at the slot. -/
private def slotRot (n : ℕ) (bit : Bool) (p : (ℕ × ℕ) × Label) : (ℕ × ℕ) × Label :=
  if p.2 = slotLabel (.inl ()) then (if bit then (p.1.2, p.1.1) else p.1, p.2)
  else if p.2 = slotLabel (.inr ((), (), false)) then
    ((p.1.1, if p.1.2 + 1 = n then 0 else p.1.2 + 1), slotLabel (.inr ((), (), true)))
  else if p.2 = slotLabel (.inr ((), (), true)) then
    ((p.1.1, if p.1.2 = 0 then n - 1 else p.1.2 - 1), slotLabel (.inr ((), (), false)))
  else p

/-- `slotRot` agrees with the rotation map of `input I.graph` via `slotVal`. -/
private theorem slotRot_val (I : USTCONInstance) (v : Fin I.n × Fin I.n) (b : Label) :
    slotRot I.n (I.adj v.1 v.2) (slotVal v, b) =
      Prod.map slotVal id ((input I.graph).rot (v, b)) := by
  obtain ⟨v₁, v₂⟩ := v
  have hrot (d : SlotLabel) : (input I.graph).rot ((v₁, v₂), slotLabel d) =
      Prod.map id slotLabel ((slotGraph I.graph (finRotate I.n)).rot ((v₁, v₂), d)) :=
    rot_extendLabels_apply _ _ (v₁, v₂) d
  unfold slotRot
  rcases eq_or_ne b (slotLabel (.inl ())) with rfl | h₁
  · rw [ite_eq_left rfl, hrot]
    by_cases hadj : I.adj v₁ v₂ = true <;> simp [slotSwap, hadj, slotVal]
  rcases eq_or_ne b (slotLabel (.inr ((), (), false))) with rfl | h₂
  · rw [ite_eq_right h₁, ite_eq_left rfl, hrot]
    simp only [rot_slotGraph_inr_false, Prod.map, slotVal, id, val_finRotate]
    congr 3
  rcases eq_or_ne b (slotLabel (.inr ((), (), true))) with rfl | h₃
  · rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_left rfl, hrot]
    simp only [rot_slotGraph_inr_true, Prod.map, slotVal, id, val_finRotate_symm]
    congr 3
  rw [ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃, input,
    rot_extendLabels_of_forall_ne _ _ _ (by rintro (⟨⟩ | ⟨⟨⟩, ⟨⟩, _ | _⟩) h <;> simp_all)]
  rfl

/-- The adjacency-matrix entry at `v` read from `encUSTCON I`. -/
private def matrixBit (v : ℕ × ℕ) (I : USTCONInstance) : Bool :=
  ((encUSTCON I)[I.n + I.s.val + I.t.val + 3 + (v.1 * I.n + v.2)]?).getD false

private theorem matrixBit_slotVal (I : USTCONInstance) (v : Fin I.n × Fin I.n) :
    matrixBit (slotVal v) I = I.adj v.1 v.2 := by
  rw [matrixBit, ← List.getD_eq_getElem?_getD]
  exact USTCONInstance.getD_encode_matrix I v.1 v.2

/-- Slot rotation map reading its adjacency bit directly from `encUSTCON I`. -/
private def inputRot (I : USTCONInstance) (p : (ℕ × ℕ) × Label) : (ℕ × ℕ) × Label :=
  slotRot I.n (matrixBit p.1 I) p

private theorem inputRot_slotVal (I : USTCONInstance) (v : Fin I.n × Fin I.n) (b : Label) :
    inputRot I (slotVal v, b) = Prod.map slotVal id ((input I.graph).rot (v, b)) := by
  rw [inputRot, matrixBit_slotVal, slotRot_val]

/-! ### Pure walk semantics and stored-register loop -/

/-- The walk in Reingold's level-`m` graph from `x` along the base-`numLabels` digits of `w`. -/
private def walkFrom (I : USTCONInstance) {m : ℕ} :
    IteratedProd (Fin I.n × Fin I.n) Label m → ℕ → ℕ → IteratedProd (Fin I.n × Fin I.n) Label m
  | x, _, 0 => x
  | x, w, j + 1 =>
    walkFrom I ((reingold base baseEquiv (input I.graph) m).neighbor x (labelOfNat w))
      (w / numLabels) j

private theorem walkFrom_eq (I : USTCONInstance) {m : ℕ}
    (x : IteratedProd (Fin I.n × Fin I.n) Label m) (w j : ℕ) :
    walkFrom I x w j = ((reingold base baseEquiv (input I.graph) m).pow j).neighbor x
      fun i ↦ labelOfNat (w / numLabels ^ (i : ℕ)) := by
  induction j generalizing x w with
  | zero => exact (neighbor_pow_zero _ _ _).symm
  | succ j ih =>
    rw [walkFrom, ih, neighbor_pow_succ]
    congr 1
    · simp
    · funext i
      simp only [Fin.tail, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]

/-- Registers of the loop simulating a single Reingold walk for a given counter. -/
private structure WalkState where
  /-- Remaining base-`numLabels` digits of the walk index. -/
  w : ℕ
  /-- Remaining walk steps to take. -/
  j : ℕ
  /-- In-place rotation-map evaluation state. -/
  ev : ReingoldEvalState (ℕ × ℕ) Label

/-- One round of the walk loop: advance an active rotation evaluation, start the next step's
evaluation, or halt once all steps have completed. -/
private def walkStep (p : WalkState × USTCONInstance) : Option WalkState :=
  let r := p.1
  let I := p.2
  if !r.ev.frames.isEmpty then
    let ev' := reingoldEvalStep base baseEquiv (slotRot I.n (matrixBit r.ev.vertex I)) r.ev
    some { r with ev := if ev'.frames.isEmpty then { ev' with lower := ev'.lower.tail } else ev' }
  else if r.j = 0 then
    none
  else
    some ⟨r.w / numLabels, r.j - 1, { r.ev with frames := [(.zig₀, labelOfNat r.w)] }⟩

/-- Initial register state for the walk indexed by `q.1` on instance `q.2`. -/
private def initWalk (q : ℕ × USTCONInstance) : WalkState :=
  ⟨q.1, walkLength (Nat.size q.2.n),
    ⟨(q.2.s.val, q.2.s.val), List.replicate (depth (Nat.size q.2.n)) 0, []⟩⟩

/-- Final register state after completing the walk of length `walkLength (Nat.size I.n)` at level
`L` indexed by `c` on instance `I`. -/
private def finalWalkAt (I : USTCONInstance) (L c : ℕ) : WalkState :=
  let x := walkFrom I (IteratedProd.mk (I.s, I.s) 0 L) c (walkLength (Nat.size I.n))
  ⟨c / numLabels ^ walkLength (Nat.size I.n), 0, ⟨slotVal x.root, (x.toList).2, []⟩⟩

private theorem finalWalkAt_vertex_fst (I : USTCONInstance) (L c : ℕ) :
    (finalWalkAt I L c).ev.vertex.1 =
      (walkFrom I (IteratedProd.mk (I.s, I.s) 0 L) c (walkLength (Nat.size I.n))).root.1.val :=
  rfl

/-- Final register state after completing the walk indexed by `c` on instance `I`. -/
private def finalWalk (I : USTCONInstance) (c : ℕ) : WalkState :=
  finalWalkAt I (depth (Nat.size I.n)) c

/-- Inductive correctness and size-invariant predicate for `walkStep` runs. -/
private inductive WalkEnds (I : USTCONInstance) (c : ℕ) (z : WalkState) : ℕ → WalkState → Prop
  | stop : walkStep (z, I) = none → WalkEnds I c z 0 z
  | step {k : ℕ} {r r' : WalkState} :
      walkStep (r, I) = some r' →
      r.w ≤ c →
      r.j ≤ walkLength (Nat.size I.n) →
      r.ev.vertex.1 < I.n →
      r.ev.vertex.2 < I.n →
      r.ev.lower.length + r.ev.frames.length ≤ depth (Nat.size I.n) + 1 →
      WalkEnds I c z k r' →
      WalkEnds I c z (k + 1) r

private theorem exists_iterate_eq_forall_not {α : Type*} (f : α → α) (P : α → Prop)
    (hfix : ∀ a, P a → f a = a) {a b : α} {N : ℕ} (hN : f^[N] a = b) (hb : P b) :
    ∃ k, f^[k] a = b ∧ ∀ i < k, ¬P (f^[i] a) := by
  obtain ⟨k, _, hk, hmin⟩ := Nat.exists_least_le (P := fun k ↦ P (f^[k] a)) (hN ▸ hb)
  refine ⟨k, ?_, hmin⟩
  rw [← hN, show N = (N - k) + k by omega, Function.iterate_add_apply,
    Function.iterate_fixed (hfix _ hk)]

private theorem length_iterate_reingoldEvalStep {V : Type*} (rotG : V × Label → V × Label)
    (s : ReingoldEvalState V Label) (i : ℕ) :
    ((reingoldEvalStep base baseEquiv rotG)^[i] s).lower.length +
      ((reingoldEvalStep base baseEquiv rotG)^[i] s).frames.length =
      s.lower.length + s.frames.length := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', length_lower_add_length_frames_reingoldEvalStep, ih]

/-- Stepping an evaluation of `reingoldEvalStep` through `walkStep` preserves `WalkEnds`. -/
private theorem walkEnds_eval (I : USTCONInstance) (c w j : ℕ) (z : WalkState)
    (hw : w ≤ c) (hj : j ≤ walkLength (Nat.size I.n))
    {L : ℕ} (hLne : L ≠ 0) (hL : L = depth (Nat.size I.n))
    (x : IteratedProd (Fin I.n × Fin I.n) Label L) (a : Label) {k : ℕ}
    (hcont : WalkEnds I c z k
      ⟨w, j, ⟨slotVal ((reingold base baseEquiv (input I.graph) L).rot (x, a)).1.root,
        (((reingold base baseEquiv (input I.graph) L).rot (x, a)).1.toList).2, []⟩⟩) :
    ∃ k', WalkEnds I c z k' ⟨w, j, ⟨slotVal x.root, (x.toList).2, [(.zig₀, a)]⟩⟩ := by
  set f := reingoldEvalStep base baseEquiv (input I.graph).rot
  set s₀ : ReingoldEvalState (Fin I.n × Fin I.n) Label := ⟨(x.toList).1, (x.toList).2, [(.zig₀, a)]⟩
  obtain ⟨N, hN⟩ := exists_iterate_reingoldEvalStep base baseEquiv (input I.graph) hLne x a []
  obtain ⟨m, hm, hlt⟩ := exists_iterate_eq_forall_not f (fun s ↦ s.frames = [])
    (fun s hs ↦ reingoldEvalStep_of_frames_eq_nil base baseEquiv _ s hs) hN rfl
  have hmpos : 0 < m := by
    by_contra hm0
    obtain rfl : m = 0 := by omega
    simp at hm
  have hstep_ev (s : ReingoldEvalState (Fin I.n × Fin I.n) Label) :
      reingoldEvalStep base baseEquiv (slotRot I.n (matrixBit (s.mapVertex slotVal).vertex I))
        (s.mapVertex slotVal) = (f s).mapVertex slotVal :=
    (reingoldEvalStep_congr base baseEquiv
      (rotG := slotRot I.n (matrixBit (s.mapVertex slotVal).vertex I))
      (rotG' := inputRot I) fun _ _ _ ↦ rfl).trans
      (reingoldEvalStep_mapVertex base baseEquiv slotVal (fun v b ↦ inputRot_slotVal I v b) s)
  have hws_step (i : ℕ) (hi : i < m) :
      let ev' := (f^[i + 1] s₀).mapVertex slotVal
      walkStep (⟨w, j, (f^[i] s₀).mapVertex slotVal⟩, I) =
        some ⟨w, j, if ev'.frames.isEmpty then { ev' with lower := ev'.lower.tail } else ev'⟩ := by
    have hne : (f^[i] s₀).frames ≠ [] := hlt i hi
    have hne' : (!(ReingoldEvalState.mapVertex slotVal (f^[i] s₀)).frames.isEmpty) = true := by
      simp [ReingoldEvalState.mapVertex, hne]
    dsimp only
    rw [walkStep]
    dsimp only
    rw [hne', ite_eq_left rfl, hstep_ev, ← Function.iterate_succ_apply' f]
  have hlen_at (i : ℕ) : ((f^[i] s₀).mapVertex slotVal).lower.length +
      ((f^[i] s₀).mapVertex slotVal).frames.length ≤ depth (Nat.size I.n) + 1 := by
    rw [ReingoldEvalState.mapVertex, length_iterate_reingoldEvalStep]
    simp [s₀, IteratedProd.length_toList, hL]
  suffices h : ∀ d < m, ∃ k', WalkEnds I c z k' ⟨w, j, (f^[m - 1 - d] s₀).mapVertex slotVal⟩ by
    have h0 := h (m - 1) (by omega)
    rw [Nat.sub_self] at h0
    simpa [s₀, ReingoldEvalState.mapVertex, IteratedProd.fst_toList] using h0
  intro d hd
  induction d with
  | zero =>
    have hws := hws_step (m - 1) (by omega)
    rw [show m - 1 + 1 = m by omega, hm] at hws
    simp only [ReingoldEvalState.mapVertex, List.isEmpty_nil, ↓reduceIte, List.tail_cons,
      IteratedProd.fst_toList] at hws
    exact ⟨k + 1, .step hws hw hj (f^[m - 1] s₀).vertex.1.isLt (f^[m - 1] s₀).vertex.2.isLt
      (hlen_at _) hcont⟩
  | succ d ih =>
    have hws := hws_step (m - 1 - (d + 1)) (by omega)
    rw [show m - 1 - (d + 1) + 1 = m - 1 - d by omega] at hws
    have hne' : (f^[m - 1 - d] s₀).frames ≠ [] := hlt _ (by omega)
    simp only [ReingoldEvalState.mapVertex, List.isEmpty_iff, hne', ↓reduceIte] at hws
    obtain ⟨k', hk'⟩ := ih (by omega)
    exact ⟨k' + 1, .step hws hw hj (f^[m - 1 - (d + 1)] s₀).vertex.1.isLt
      (f^[m - 1 - (d + 1)] s₀).vertex.2.isLt (hlen_at _) hk'⟩

/-- Every walk of `j` steps reaches its endpoint under `WalkEnds`. -/
private theorem walkEnds_walk (I : USTCONInstance) (c : ℕ) {L : ℕ}
    (hLne : L ≠ 0) (hL : L = depth (Nat.size I.n)) :
    ∀ j w (x : IteratedProd (Fin I.n × Fin I.n) Label L),
      w ≤ c → j ≤ walkLength (Nat.size I.n) →
      ∃ k, WalkEnds I c
        ⟨w / numLabels ^ j, 0,
          ⟨slotVal (walkFrom I x w j).root, ((walkFrom I x w j).toList).2, []⟩⟩
        k ⟨w, j, ⟨slotVal x.root, (x.toList).2, []⟩⟩ := by
  intro j
  induction j with
  | zero =>
    intro w x _ _
    simp only [pow_zero, Nat.div_one, walkFrom]
    exact ⟨0, .stop (by simp [walkStep])⟩
  | succ j ih =>
    intro w x hw hj
    set rot := (reingold base baseEquiv (input I.graph) L).rot (x, labelOfNat w)
    obtain ⟨k, hk⟩ := ih (w / numLabels) rot.1 ((Nat.div_le_self w _).trans hw) (by omega)
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    obtain ⟨k', hk'⟩ := walkEnds_eval I c (w / numLabels) j _
      ((Nat.div_le_self w _).trans hw) (by omega) hLne hL x (labelOfNat w) hk
    refine ⟨k' + 1, .step (by simp [walkStep]) hw hj x.root.1.isLt x.root.2.isLt ?_ hk'⟩
    simp [IteratedProd.length_toList, hL]

private theorem walkEnds_init (q : ℕ × USTCONInstance) :
    ∃ k, WalkEnds q.2 q.1 (finalWalk q.2 q.1) k (initWalk q) := by
  obtain ⟨c, I⟩ := q
  have h := walkEnds_walk I c (by simp [depth]) rfl (walkLength (Nat.size I.n)) c
    (IteratedProd.mk (I.s, I.s) 0 (depth (Nat.size I.n))) le_rfl le_rfl
  simpa [initWalk, finalWalk, finalWalkAt, slotVal, IteratedProd.toList_mk] using h

private theorem finalWalk_bounds (I : USTCONInstance) (c : ℕ) :
    (finalWalk I c).ev.vertex.1 < I.n ∧ (finalWalk I c).ev.vertex.2 < I.n ∧
      (finalWalk I c).ev.lower.length + (finalWalk I c).ev.frames.length ≤
        depth (Nat.size I.n) + 1 := by
  have aux {L : ℕ} (hL : L = depth (Nat.size I.n)) :
      (finalWalkAt I L c).ev.vertex.1 < I.n ∧ (finalWalkAt I L c).ev.vertex.2 < I.n ∧
        (finalWalkAt I L c).ev.lower.length + (finalWalkAt I L c).ev.frames.length ≤
          depth (Nat.size I.n) + 1 := by
    set x := walkFrom I (IteratedProd.mk (I.s, I.s) 0 L) c (walkLength (Nat.size I.n))
    exact ⟨x.root.1.isLt, x.root.2.isLt, by simp [finalWalkAt, IteratedProd.length_toList, hL]⟩
  exact aux rfl

/-! ### Encodings and space bounds -/

/-- Labels encoded as elements of a fixed finite type. -/
private abbrev encLab : Label ↪ List Bool :=
  encFinite Label

/-- Evaluation frames encoded as elements of a fixed finite type. -/
private abbrev encFrame : ReingoldPc × Label ↪ List Bool :=
  encFinite (ReingoldPc × Label)

/-- Encoding of `ReingoldEvalState (ℕ × ℕ) Label`. -/
private enc_structure encEval : ReingoldEvalState (ℕ × ℕ) Label where
  vertex : (encProd encNat encNat), lower : (encList encLab), frames : (encList encFrame)

/-- Encoding of `WalkState`. -/
private enc_structure encWalkState : WalkState logspace where
  w : encNat, j : encNat, ev : encEval

/-- Fixed linear constant for encoded `WalkState` length bounds. -/
private def walkStateConst : ℕ :=
  2500000 + 9600 * (2 * (Nat.card Label + Nat.card (ReingoldPc × Label)) + 1)

private theorem length_encWalkState_le {I : USTCONInstance} {c : ℕ} {r : WalkState}
    (hw : r.w ≤ c) (hj : r.j ≤ walkLength (Nat.size I.n))
    (hv₁ : r.ev.vertex.1 < I.n) (hv₂ : r.ev.vertex.2 < I.n)
    (hlen : r.ev.lower.length + r.ev.frames.length ≤ depth (Nat.size I.n) + 1) :
    (encWalkState r).length ≤
      walkStateConst * ((encNat c).length + Nat.log2 (encUSTCON I).length + 1) := by
  set K := 2 * (Nat.card Label + Nat.card (ReingoldPc × Label)) + 1
  have hsz : Nat.size I.n ≤ Nat.log2 (encUSTCON I).length + 1 := I.size_n_le_log2
  have h1 : (encNat r.w).length ≤ (encNat c).length := length_encNat_mono hw
  have h2 : (encNat r.j).length ≤ walkLength (Nat.size I.n) :=
    (length_encNat_le_self r.j).trans hj
  have h3 : (encNat r.ev.vertex.1).length ≤ Nat.log2 (encUSTCON I).length + 1 :=
    (length_encNat_mono hv₁.le).trans (by rw [length_encNat_eq_size]; exact hsz)
  have h4 : (encNat r.ev.vertex.2).length ≤ Nat.log2 (encUSTCON I).length + 1 :=
    (length_encNat_mono hv₂.le).trans (by rw [length_encNat_eq_size]; exact hsz)
  have h5 : (encList encLab r.ev.lower).length ≤ r.ev.lower.length * K :=
    (length_encList_le encLab r.ev.lower fun a _ ↦ (length_encFinite_lt a).le).trans
      (Nat.mul_le_mul_left _ (by omega))
  have h6 : (encList encFrame r.ev.frames).length ≤ r.ev.frames.length * K :=
    (length_encList_le encFrame r.ev.frames fun a _ ↦ (length_encFinite_lt a).le).trans
      (Nat.mul_le_mul_left _ (by omega))
  have h7 : (encList encLab r.ev.lower).length + (encList encFrame r.ev.frames).length ≤
      (depth (Nat.size I.n) + 1) * K := by
    calc _ ≤ r.ev.lower.length * K + r.ev.frames.length * K := Nat.add_le_add h5 h6
      _ = (r.ev.lower.length + r.ev.frames.length) * K := (Nat.add_mul ..).symm
      _ ≤ (depth (Nat.size I.n) + 1) * K := Nat.mul_le_mul_right K hlen
  have hd : depth (Nat.size I.n) + 1 ≤ 600 * (Nat.log2 (encUSTCON I).length + 1) := by
    simp only [depth]; omega
  have hwl : walkLength (Nat.size I.n) ≤ 150000 * (Nat.log2 (encUSTCON I).length + 1) := by
    simp only [walkLength, depth]; omega
  have h8 : (encList encLab r.ev.lower).length + (encList encFrame r.ev.frames).length ≤
      600 * K * (Nat.log2 (encUSTCON I).length + 1) :=
    h7.trans (by nlinarith [Nat.mul_le_mul_right K hd])
  have hframe : (encWalkState r).length ≤ 16 * ((encNat r.w).length + (encNat r.j).length +
      (encNat r.ev.vertex.1).length + (encNat r.ev.vertex.2).length +
      (encList encLab r.ev.lower).length + (encList encFrame r.ev.frames).length + 1) := by
    enc_len [encWalkState_apply, encWalkStateFields, encEval_apply, encEvalFields]
  have hconst : walkStateConst = 2500000 + 9600 * K := rfl
  rw [hconst]
  nlinarith [Nat.zero_le (K * (encNat c).length)]

/-! ### Space certificates for the header, step, walk, and enumeration -/

private theorem toSTCON_logSpace :
    ComputableInLogSpace USTCONInstance.toSTCONInstance encUSTCON encSTCON :=
  .of_eq fun _ ↦ rfl

private theorem n_inSpace :
    ComputableInSpaceWithOutput (fun I : USTCONInstance ↦ I.n) encUSTCON encNat
      fun I ↦ Nat.log2 (encUSTCON I).length :=
  ComputableInLogSpace.unaryToBinary_inSpace
    (STCONInstance.computableInLogSpace_n_unary toSTCON_logSpace)

private theorem s_inSpace :
    ComputableInSpaceWithOutput (fun I : USTCONInstance ↦ I.s.val) encUSTCON encNat
      fun I ↦ Nat.log2 (encUSTCON I).length :=
  ComputableInLogSpace.unaryToBinary_inSpace
    (STCONInstance.computableInLogSpace_s_val_unary toSTCON_logSpace)

private theorem t_inSpace :
    ComputableInSpaceWithOutput (fun I : USTCONInstance ↦ I.t.val) encUSTCON encNat
      fun I ↦ Nat.log2 (encUSTCON I).length :=
  ComputableInLogSpace.unaryToBinary_inSpace
    (STCONInstance.computableInLogSpace_t_val_unary toSTCON_logSpace)

private theorem sizeN_inSpace :
    ComputableInSpaceWithOutput (fun I : USTCONInstance ↦ Nat.size I.n) encUSTCON encNat
      fun I ↦ Nat.log2 (encUSTCON I).length :=
  budget_comp_linear natSize n_inSpace

private theorem budget_scale {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {f : α → ℕ}
    (k : ℕ) (hf : ComputableInSpaceWithOutput f encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x ↦ k * f x) encIn encNat Bs :=
  budget_natMul (budget_const k) hf

private theorem depth_inSpace :
    ComputableInSpaceWithOutput (fun I : USTCONInstance ↦ depth (Nat.size I.n)) encUSTCON encNat
      fun I ↦ Nat.log2 (encUSTCON I).length :=
  budget_natAdd (budget_scale 16 sizeN_inSpace) (budget_const 524)

private theorem walkLength_inSpace :
    ComputableInSpaceWithOutput
      (fun I : USTCONInstance ↦ walkLength (Nat.size I.n)) encUSTCON encNat
      fun I ↦ Nat.log2 (encUSTCON I).length :=
  budget_scale 4 (budget_natAdd (budget_scale 2 sizeN_inSpace) (budget_scale 65 depth_inSpace))

private theorem numWalks_inSpace :
    ComputableInSpaceWithOutput (fun I : USTCONInstance ↦ numLabels ^ walkLength (Nat.size I.n))
      encUSTCON encNat fun I ↦ Nat.log2 (encUSTCON I).length :=
  budget_natPow_constBase numLabels walkLength_inSpace
    (.of_le_linear 4168 140408 fun I ↦ by
      have hsz : Nat.size I.n ≤ Nat.log2 (encUSTCON I).length + 1 := I.size_n_le_log2
      simp only [walkLength, depth]
      omega)

private theorem zeroLabels_inSpace :
    ComputableInSpaceWithOutput
      (fun I : USTCONInstance ↦ List.replicate (depth (Nat.size I.n)) (0 : Label))
      encUSTCON (encList encLab) fun I ↦ Nat.log2 (encUSTCON I).length := by
  have hcons : ComputableInSpaceWithOutput (fun l : List Label ↦ (0 : Label) :: l)
      (encList encLab) (encList encLab) fun l ↦ (encList encLab l).length := by space
  have hiter (k : ℕ) : ((fun l : List Label ↦ (0 : Label) :: l)^[k] []) = List.replicate k 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ]
  set M := 2 * (encLab 0).length + 1
  have hrun := budget_iterate depth_inSpace (budget_const ([] : List Label)) hcons
    (B := fun I ↦ depth (Nat.size I.n) * M)
    (fun I k hk ↦ by
      rw [hiter]
      exact (length_encList_le encLab _ fun a ha ↦ by
        rw [List.eq_of_mem_replicate ha]).trans (by
        rw [List.length_replicate]
        exact Nat.mul_le_mul_right M hk))
    (.of_le_linear (16 * M) (540 * M) fun I ↦ by
      have hsz : Nat.size I.n ≤ Nat.log2 (encUSTCON I).length + 1 := I.size_n_le_log2
      have hd : depth (Nat.size I.n) ≤ 16 * Nat.log2 (encUSTCON I).length + 540 := by
        simp only [depth]; omega
      nlinarith)
  exact hrun.of_enc_eq fun I ↦ by rw [hiter]

/-- `slotRot` is computable in linear space in its encoded arguments. -/
private theorem slotRot_inSpace :
    ComputableInSpaceWithOutput (fun q : (ℕ × Bool) × (ℕ × ℕ) × Label ↦ slotRot q.1.1 q.1.2 q.2)
      (encProd (encProd encNat encBool) (encProd (encProd encNat encNat) encLab))
      (encProd (encProd encNat encNat) encLab)
      fun q ↦ (encProd (encProd encNat encBool)
        (encProd (encProd encNat encNat) encLab) q).length := by
  let encS := encProd (encProd encNat encBool) (encProd (encProd encNat encNat) encLab)
  have hb : ComputableInSpaceWithOutput (fun q : (ℕ × Bool) × (ℕ × ℕ) × Label ↦ q.2.2)
      encS encLab fun q ↦ (encS q).length := by space
  have _ := budget_finite (encC := encBool) (fun b : Label ↦ decide (b = slotLabel (.inl ()))) hb
  have _ := budget_finite (encC := encBool)
    (fun b : Label ↦ decide (b = slotLabel (.inr ((), (), false)))) hb
  have _ := budget_finite (encC := encBool)
    (fun b : Label ↦ decide (b = slotLabel (.inr ((), (), true)))) hb
  space [slotRot]

/-- Recursive-call branch of `reingoldEvalStep` advancing to `nextPc`. -/
private def evalCall (nextPc : ReingoldPc)
    (q : (ℕ × Bool) × ReingoldEvalState (ℕ × ℕ) Label) : ReingoldEvalState (ℕ × ℕ) Label :=
  let b := q.2.lower.headD 0
  let l := q.2.lower.tail
  let a := (q.2.frames.headD (.zig₀, 0)).2
  let rest := q.2.frames.tail
  if l.isEmpty then
    ⟨(slotRot q.1.1 q.1.2 (q.2.vertex, b)).1, [(slotRot q.1.1 q.1.2 (q.2.vertex, b)).2],
      (nextPc, a) :: rest⟩
  else ⟨q.2.vertex, l, (.zig₀, b) :: (nextPc, a) :: rest⟩

/-- Base-graph `H`-step branch of `reingoldEvalStep` advancing from `pc` to `nextPc`. -/
private def evalHStep (pc nextPc : ReingoldPc)
    (q : (ℕ × Bool) × ReingoldEvalState (ℕ × ℕ) Label) : ReingoldEvalState (ℕ × ℕ) Label :=
  let b := q.2.lower.headD 0
  let l := q.2.lower.tail
  let a := (q.2.frames.headD (.zig₀, 0)).2
  let rest := q.2.frames.tail
  ⟨q.2.vertex, (reingoldHStep base baseEquiv pc (b, a)).1 :: l,
    (nextPc, (reingoldHStep base baseEquiv pc (b, a)).2) :: rest⟩

/-- Dispatch body of `reingoldEvalStep` for a given program counter. -/
private def evalBranch :
    ReingoldPc → (ℕ × Bool) × ReingoldEvalState (ℕ × ℕ) Label → ReingoldEvalState (ℕ × ℕ) Label
  | .zig₀ => evalHStep .zig₀ .call₀
  | .call₀ => evalCall .zag₀
  | .zag₀ => evalHStep .zag₀ .zig₁
  | .zig₁ => evalHStep .zig₁ .call₁
  | .call₁ => evalCall .zag₁
  | .zag₁ => evalHStep .zag₁ .finish
  | .finish => fun q ↦
    ⟨q.2.vertex, reingoldFinish baseEquiv (q.2.frames.headD (.zig₀, 0)).2 ::
      q.2.lower.headD 0 :: q.2.lower.tail, q.2.frames.tail⟩

/-- One step of `reingoldEvalStep` with `slotRot` is computable in linear space. -/
private theorem reingoldEvalStep_inSpace :
    ComputableInSpaceWithOutput
      (fun q : (ℕ × Bool) × ReingoldEvalState (ℕ × ℕ) Label ↦
        reingoldEvalStep base baseEquiv (slotRot q.1.1 q.1.2) q.2)
      (encProd (encProd encNat encBool) encEval) encEval
      fun q ↦ (encProd (encProd encNat encBool) encEval q).length := by
  let encQ := encProd (encProd encNat encBool) encEval
  let B (q : (ℕ × Bool) × ReingoldEvalState (ℕ × ℕ) Label) := (encQ q).length
  have hnb := fst (encProd encNat encBool) encEval
  have hev := snd (encProd encNat encBool) encEval
  have hlow := encEval_lower_budget hev
  have hfrs := encEval_frames_budget hev
  have hb := budget_headD (0 : Label) hlow
  have hfr := budget_headD ((.zig₀, 0) : ReingoldPc × Label) hfrs
  have hpc : ComputableInSpaceWithOutput (fun q ↦ (q.2.frames.headD (.zig₀, 0)).1) encQ
      (encFinite ReingoldPc) B := budget_finite Prod.fst hfr
  have _ := budget_comp_linear slotRot_inSpace
    (budget_prod hnb (budget_prod (encEval_vertex_budget hev) hb))
  have hcall (nextPc : ReingoldPc) : ComputableInSpaceWithOutput (evalCall nextPc) encQ encEval B :=
    by
    have _ := budget_finite (encC := encFrame) (fun fr : ReingoldPc × Label ↦ (nextPc, fr.2)) hfr
    have _ := budget_finite (encC := encFrame) (fun b : Label ↦ (ReingoldPc.zig₀, b)) hb
    space [evalCall]
  have hhstep (pc nextPc : ReingoldPc) :
      ComputableInSpaceWithOutput (evalHStep pc nextPc) encQ encEval B := by
    have _ := budget_finite (encC := encLab)
      (fun p : Label × (ReingoldPc × Label) ↦ (reingoldHStep base baseEquiv pc (p.1, p.2.2)).1)
      (budget_prod hb hfr)
    have _ := budget_finite (encC := encFrame)
      (fun p : Label × (ReingoldPc × Label) ↦
        (nextPc, (reingoldHStep base baseEquiv pc (p.1, p.2.2)).2)) (budget_prod hb hfr)
    space [evalHStep]
  have hfin : ComputableInSpaceWithOutput (evalBranch .finish) encQ encEval B := by
    have _ := budget_finite (encC := encLab)
      (fun fr : ReingoldPc × Label ↦ reingoldFinish baseEquiv fr.2) hfr
    space [evalBranch]
  have hdisp : ComputableInSpaceWithOutput
      (fun q ↦ evalBranch (q.2.frames.headD (.zig₀, 0)).1 q) encQ encEval B :=
    finite_cases hpc fun pc ↦ by
      cases pc
      · exact hhstep .zig₀ .call₀
      · exact hcall .zag₀
      · exact hhstep .zag₀ .zig₁
      · exact hhstep .zig₁ .call₁
      · exact hcall .zag₁
      · exact hhstep .zag₁ .finish
      · exact hfin
  refine (budget_ite (budget_boolOr (budget_isEmpty hlow) (budget_isEmpty hfrs))
    hev hdisp).of_enc_eq fun ⟨⟨_, _⟩, ⟨_, low, frs⟩⟩ ↦ ?_
  apply congrArg encEval
  rcases low with _ | ⟨_, l⟩
  · simp [reingoldEvalStep]
  · rcases frs with _ | ⟨⟨pc, _⟩, _⟩
    · simp [reingoldEvalStep]
    · cases pc <;> cases l <;> rfl

/-- One round of `walkStep` is computable in context space. -/
private theorem walkStep_inSpace :
    ComputableInSpaceWithOutput walkStep (encProd encWalkState encUSTCON)
      (encSilentOption encWalkState)
      fun p ↦ (encWalkState p.1).length + Nat.log2 (encUSTCON p.2).length := by
  let Bs (p : WalkState × USTCONInstance) :=
    (encWalkState p.1).length + Nat.log2 (encUSTCON p.2).length
  have hctx : CoversContext encWalkState encUSTCON Bs := .refl _
  have hn := budget_ofInput n_inSpace hctx (.of_le fun _ ↦ Nat.le_add_left _ _)
  have hs := budget_ofInput s_inSpace hctx (.of_le fun _ ↦ Nat.le_add_left _ _)
  have ht := budget_ofInput t_inSpace hctx (.of_le fun _ ↦ Nat.le_add_left _ _)
  have hreg := budget_registers hctx
  have hw := encWalkState_w_budget hreg
  have hj := encWalkState_j_budget hreg
  have hev := encWalkState_ev_budget hreg
  have hv := encEval_vertex_budget hev
  have haddr : ComputableInSpaceWithOutput
      (fun p : WalkState × USTCONInstance ↦
        p.2.n + p.2.s.val + p.2.t.val + 3 + (p.1.ev.vertex.1 * p.2.n + p.1.ev.vertex.2))
      (encProd encWalkState encUSTCON) encNat Bs := by space
  have hbit :
    ComputableInSpaceWithOutput (fun p : WalkState × USTCONInstance ↦ matrixBit p.1.ev.vertex p.2)
      (encProd encWalkState encUSTCON) encBool Bs :=
    budget_optionGetD false (budget_inputBit haddr hctx)
  have hev' := budget_comp_linear reingoldEvalStep_inSpace
    (budget_prod (budget_prod hn hbit) hev)
  have hev'' := budget_ite (budget_isEmpty (encEval_frames_budget hev'))
    (encEval_mk_budget (encEval_vertex_budget hev')
      (budget_tail (encEval_lower_budget hev')) (encEval_frames_budget hev'))
    hev'
  have hlab : ComputableInSpaceWithOutput (fun p : WalkState × USTCONInstance ↦ labelOfNat p.1.w)
      (encProd encWalkState encUSTCON) encLab Bs :=
    budget_finite (Fintype.equivFin Label).symm (budget_finMod numLabels_pos hw)
  have hfr0 : ComputableInSpaceWithOutput
      (fun p : WalkState × USTCONInstance ↦ (ReingoldPc.zig₀, labelOfNat p.1.w))
      (encProd encWalkState encUSTCON) encFrame Bs :=
    budget_finite (fun a : Label ↦ (ReingoldPc.zig₀, a)) hlab
  have hbr1 := budget_optionSome (encWalkState_mk_budget hw hj hev'')
  have hbr2 := budget_ite (budget_natIsZero hj) (budget_const none)
    (budget_optionSome (encWalkState_mk_budget
      (budget_natDiv hw (budget_const numLabels)) (budget_natPred hj)
      (encEval_mk_budget hv (encEval_lower_budget hev) (budget_cons hfr0 (budget_const [])))))
  exact (budget_ite (budget_boolNot (budget_isEmpty (encEval_frames_budget hev)))
    hbr1 hbr2).of_enc_eq fun p ↦ by
      congr 1
      simp only [walkStep, decide_eq_true_eq]

/-- Initial walk state in context space. -/
private theorem initWalk_inSpace :
    ComputableInSpaceWithOutput initWalk (encProd encNat encUSTCON) encWalkState
      fun q ↦ (encNat q.1).length + Nat.log2 (encUSTCON q.2).length := by
  let Bs (q : ℕ × USTCONInstance) := (encNat q.1).length + Nat.log2 (encUSTCON q.2).length
  have hctx : CoversContext encNat encUSTCON Bs := .refl _
  have _ := budget_registers hctx
  have _ := budget_ofInput walkLength_inSpace hctx (.of_le fun _ ↦ Nat.le_add_left _ _)
  have _ := budget_ofInput s_inSpace hctx (.of_le fun _ ↦ Nat.le_add_left _ _)
  have _ := budget_ofInput zeroLabels_inSpace hctx (.of_le fun _ ↦ Nat.le_add_left _ _)
  space [initWalk]

/-- Whether the walk of index `q.1` on `q.2` reaches target `q.2.t`, in context space. -/
private theorem walkReaches_inSpace :
    ComputableInSpaceWithOutput
      (fun q : ℕ × USTCONInstance ↦ decide ((finalWalk q.2 q.1).ev.vertex.1 = q.2.t.val))
      (encProd encNat encUSTCON) encBool
      fun q ↦ (encNat q.1).length + Nat.log2 (encUSTCON q.2).length := by
  let S (q : ℕ × USTCONInstance) := 2 * (encNat q.1).length + Nat.log2 (encUSTCON q.2).length + 2
  have hlog (q : ℕ × USTCONInstance) : Nat.log2 (encProd encNat encUSTCON q).length ≤ S q :=
    log2_length_encProd_le encNat encUSTCON q
  have hstep :
    ComputableInSpaceWithOutput (fun p : WalkState × (ℕ × USTCONInstance) ↦ walkStep (p.1, p.2.2))
      (encProd encWalkState (encProd encNat encUSTCON)) (encSilentOption encWalkState)
      fun p ↦ (encWalkState p.1).length + S p.2 :=
    walkStep_inSpace.comp_logSpace_context (f := fun p : WalkState × (ℕ × USTCONInstance) ↦
      (p.1, p.2.2)) (by fun_prop) (.of_le fun p ↦ by simp only [S]; omega) hlog
  have hloop := loopWith_of_invariant
    (f := fun q : ℕ × USTCONInstance ↦ finalWalk q.2 q.1)
    (B := fun q : ℕ × USTCONInstance ↦
      walkStateConst * ((encNat q.1).length + Nat.log2 (encUSTCON q.2).length + 1) + S q)
    (fun q k r ↦ WalkEnds q.2 q.1 (finalWalk q.2 q.1) k r)
    initWalk_inSpace hstep walkEnds_init
    (fun q m r r' h hs ↦ by
      cases h with
      | stop hnone =>
        rw [hnone] at hs
        cases hs
      | step hsome _ _ _ _ _ hnext =>
        rw [hsome] at hs
        cases hs
        exact ⟨_, Nat.lt_succ_self _, hnext⟩)
    (fun q m r h hs ↦ by
      cases h with
      | stop => rfl
      | step hsome =>
        rw [hsome] at hs
        cases hs)
    (fun q m r h ↦ by
      obtain ⟨c, I⟩ := q
      cases h with
      | stop =>
        obtain ⟨hv₁, hv₂, hlen⟩ := finalWalk_bounds I c
        exact Nat.add_le_add_right
          (length_encWalkState_le (Nat.div_le_self c _) (Nat.zero_le _) hv₁ hv₂ hlen) _
      | step _ hw hj hv₁ hv₂ hlen _ =>
        exact Nat.add_le_add_right (length_encWalkState_le hw hj hv₁ hv₂ hlen) _)
  have hfinal : ComputableInSpaceWithOutput (fun q : ℕ × USTCONInstance ↦ finalWalk q.2 q.1)
      (encProd encNat encUSTCON) encWalkState
      fun q ↦ (encNat q.1).length + Nat.log2 (encUSTCON q.2).length :=
    hloop.weaken (.of_le_linear (walkStateConst + 6) (walkStateConst + 6) fun q ↦ by
      have := hlog q
      simp only [S] at this ⊢
      nlinarith)
  have hctx : CoversContext encNat encUSTCON
      (fun q ↦ (encNat q.1).length + Nat.log2 (encUSTCON q.2).length) := .refl _
  have _ := budget_ofInput t_inSpace hctx (.of_le fun _ ↦ Nat.le_add_left _ _)
  space

/-- Deciding `USTCON` within `ComputableInSpaceWithOutput` for budget `log₂ |encUSTCON I|`. -/
private theorem decide_inSpace :
    ComputableInSpaceWithOutput (fun I : USTCONInstance ↦ decide (I ∈ USTCON)) encUSTCON encBool
      fun I ↦ Nat.log2 (encUSTCON I).length := by
  have hany : ComputableInSpaceWithOutput
      (fun I : USTCONInstance ↦ (List.range (numLabels ^ walkLength (Nat.size I.n))).any fun c ↦
        decide ((finalWalk I c).ev.vertex.1 = I.t.val))
      encUSTCON encBool fun I ↦ Nat.log2 (encUSTCON I).length :=
    (numWalks_inSpace.anyWith walkReaches_inSpace).weaken
      (.of_le_linear 2 0 fun _ ↦ by omega)
  refine hany.of_enc_eq fun I ↦ ?_
  apply congrArg encBool
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  simp only [List.mem_range, decide_eq_true_eq]
  rw [USTCON, Set.mem_ofPred_eq,
    reachable_iff_exists_walk_of_le_two_pow I.graph (Nat.lt_size_self I.n).le I.s I.t]
  have hroot (c : ℕ) : (finalWalk I c).ev.vertex.1 = I.t.val ↔
      (((graph I.graph (Nat.size I.n)).pow (walkLength (Nat.size I.n))).neighbor
        (start I.s (Nat.size I.n))
        fun i ↦ labelOfNat (c / numLabels ^ (i : ℕ))).root.1 = I.t := by
    have h := finalWalkAt_vertex_fst I (depth (Nat.size I.n)) c
    rw [finalWalk, h, ← Fin.ext_iff]
    rw [walkFrom_eq]
    rfl
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨c, _, hc⟩ ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := exists_labelOfNat_eq (walkLength (Nat.size I.n)) k
    exact ⟨c, hc, (hroot c).2 hk⟩
  · exact ⟨fun i ↦ labelOfNat (c / numLabels ^ (i : ℕ)), (hroot c).1 hc⟩

end

public section

/-- **Undirected connectivity in space `O(log n)`**: the decision of undirected `s`–`t`
connectivity is computable from the encoded instance in space linear in the logarithm of its
length. -/
theorem computableInO_decide : ∃ t, ComputableInO
    (fun I : USTCONInstance ↦ decide (I ∈ USTCON)) encUSTCON encBool t
    fun I ↦ Nat.log2 (encUSTCON I).length + 1 := by
  obtain ⟨t, c, ht, -⟩ := decide_inSpace
  exact ⟨t, max c 1, ht.mono
    (fun I ↦ by have := le_max_right c 1; nlinarith)
    (fun I ↦ Nat.mul_le_mul (le_max_left c 1) (by dsimp only; omega))⟩

/-- **Reingold's theorem**: deciding undirected `s`–`t` connectivity is computable in logarithmic
space, on encodings of instances by their adjacency matrices. -/
theorem computableInLogSpace_decide :
    ComputableInLogSpace (fun I : USTCONInstance ↦ decide (I ∈ USTCON)) encUSTCON encBool :=
  decide_inSpace.computableInLogSpace

end

end Cslib.USTCON
