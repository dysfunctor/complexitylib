/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.TSP.HeldKarp
public import CslibFrontier.Computability.Complexity.Problems.TSP
public import CslibFrontier.Computability.Complexity.FineGrained
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTimePow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.StreamPasses
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deciding `TSP` by the Bellman–Held–Karp algorithm

This file connects the Bellman–Held–Karp dynamic program
`Cslib.Algorithms.Lean.TSP.heldKarp` [Bellman1962] [HeldKarp1962] to the decision problem
`Cslib.Complexity.TSP` on instances `x : TSPInstance` and certifies its exponential running time
on deterministic multi-tape Turing machines.

An instance `x` with `x.dist.length = n + 1` has the cities `0, …, n` at distances
`TSP.dist x.dist i j`, and it belongs to `TSP` when some ordering of all cities has closed tour
length at most `x.bound`. The tour length is the closed-walk cost `cycleCost (dist x.dist)`
(`TSP.tourLength_eq_cycleCost`), which is invariant under rotation (`cycleCost_append_comm`), so
such a tour can be taken to start at city `0`, which is the normal form `heldKarp` optimizes over.

For the multi-tape Turing-machine realization, the DP table of `2 ^ n` subset rows (each row
holding `n + 1` optional binary tour costs `List (Option ℕ)`) is processed in streaming passes
via a cyclic bit-rotation butterfly (`evens table ++ passOdds row i table`): each pass pairs
adjacent even/odd entries (`i ∉ S` vs. `i ∈ S`), relaxes `S` from `S \ {i}`, and moves bit `i`
to the back of the table ordering so that `n` passes restore the original order and complete one
Bellman–Held–Karp stage, repeated `n` times (`O(2 ^ n · poly(|encTSP x|))` total steps, with zero
quadratic `4 ^ n` table-copying overhead). Composing with the polynomial-time reduction
`HamCycle.toTSP` decides `HamCycle` within `2 ^ (n - 1) · poly(|encGraph G|)` multi-tape steps.

## Main definitions

* `Cslib.Complexity.TSP.heldKarpDecide`: run `heldKarp` on the distance matrix and compare the
  optimal tour length with the budget.

## Main results

* `Cslib.Complexity.TSP.tourLength_eq_cycleCost`: tour length is the cost of the closed walk.
* `Cslib.Complexity.TSP.mem_TSP_iff_heldKarp_le`: `x ∈ TSP` exactly when the Bellman–Held–Karp
  optimum is at most `x.bound`.
* `Cslib.Complexity.TSP.heldKarpDecide_eq_true_iff`: `heldKarpDecide` decides `TSP`.
* `Cslib.Complexity.TSP.exists_computableInO_heldKarpDecide`,
  `Cslib.Complexity.TSP.decidableInExpTime`: `TSP` is decidable on multi-tape Turing machines in
  time `2 ^ (n - 1) · poly(|encTSP x|)`.
* `Cslib.Complexity.HamCycle.heldKarpDecide_toTSP_eq_true_iff`,
  `Cslib.Complexity.HamCycle.exists_computableInO_heldKarpDecide_toTSP`,
  `Cslib.Complexity.HamCycle.decidableInExpTime`: `HamCycle` is decidable on multi-tape Turing
  machines in time `2 ^ (n - 1) · poly(|encGraph G|)` through `HamCycle.toTSP`.

## References

* [R. Bellman, *Dynamic programming treatment of the travelling salesman problem*][Bellman1962]
* [M. Held and R. M. Karp, *A dynamic programming approach to sequencing
  problems*][HeldKarp1962]
* [F. V. Fomin and D. Kratsch, *Exact Exponential Algorithms*][FominKratsch2010], Section 1.2
-/

public section

namespace Cslib.Complexity.TSP

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TSP

/-- The length of a tour is the cost of the closed walk through its cities under `dist D`. -/
theorem tourLength_eq_cycleCost (D : List (List ℕ)) (p : List ℕ) :
    tourLength D p = cycleCost (dist D) p :=
  rfl

private theorem walkCost_succ_eq_tourLength (D : List (List ℕ)) {n : ℕ} (L : List (Fin n)) :
    walkCost (fun i j : Fin (n + 1) => dist D i j) 0 (L.map Fin.succ) 0 =
      tourLength D (0 :: L.map fun i : Fin n => (i : ℕ) + 1) := by
  rw [tourLength_eq_cycleCost, cycleCost_cons,
    ← walkCost_map Fin.val (dist D) (0 : Fin (n + 1)) (L.map Fin.succ) 0]
  simp only [List.map_map, Function.comp_def, Fin.val_succ, Fin.val_zero]

/-- **`TSP` by the Bellman–Held–Karp algorithm.** An instance with `n + 1` cities belongs to
`TSP` exactly when the optimal tour computed by `heldKarp` has length at most the budget. -/
theorem mem_TSP_iff_heldKarp_le {x : TSPInstance} {n : ℕ} (hn : x.dist.length = n + 1) :
    x ∈ TSP ↔ heldKarp (fun i j : Fin (n + 1) => dist x.dist i j) ≤ x.bound := by
  set d : Fin (n + 1) → Fin (n + 1) → ℕ := fun i j => dist x.dist i j
  constructor
  · rintro ⟨p, hp, hb⟩
    rw [hn] at hp
    obtain ⟨A, B, rfl⟩ := List.append_of_mem (hp.symm.subset (List.mem_range.2 (Nat.succ_pos n)))
    have hp' : (0 :: (B ++ A)).Perm (List.range (n + 1)) := List.perm_append_comm.symm.trans hp
    have hrot : tourLength x.dist (A ++ 0 :: B) = tourLength x.dist (0 :: (B ++ A)) :=
      cycleCost_append_comm (dist x.dist) A (0 :: B)
    have hnd := hp'.nodup_iff.2 List.nodup_range
    have hpos : ∀ v ∈ B ++ A, v ≠ 0 := fun v hv h => (List.nodup_cons.1 hnd).1 (h ▸ hv)
    have hR : ∀ v ∈ B ++ A, v - 1 < n := fun v hv => by
      have h1 := List.mem_range.1 (hp'.subset (List.mem_cons_of_mem _ hv))
      have h2 := hpos v hv
      omega
    set L : List (Fin n) := (B ++ A).pmap (fun v hv => ⟨v - 1, hv⟩) hR
    have hLmap : L.map (fun i : Fin n => (i : ℕ) + 1) = B ++ A := by
      rw [List.map_pmap]
      refine List.pmap_eq_self.2 fun v hv => ?_
      have := hpos v hv
      dsimp only; omega
    have hLnd : L.Nodup :=
      (hLmap ▸ (List.nodup_cons.1 hnd).2 : (L.map _).Nodup).of_map _
    have hLuniv : L.toFinset = Finset.univ := by
      ext i
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      obtain ⟨j, hj, hji⟩ := List.mem_map.1 (hLmap.symm ▸ (List.mem_cons.1
        (hp'.symm.subset (List.mem_range.2 (Nat.succ_lt_succ i.isLt)))).resolve_left
          (Nat.succ_ne_zero i))
      exact Fin.ext (by omega : (j : ℕ) = i) ▸ hj
    calc heldKarp d ≤ walkCost d 0 (L.map Fin.succ) 0 :=
          (isLeast_heldKarp d).2 ⟨L, hLnd, hLuniv, rfl⟩
      _ = tourLength x.dist (A ++ 0 :: B) := by rw [walkCost_succ_eq_tourLength, hLmap, hrot]
      _ ≤ x.bound := hb
  · intro h
    obtain ⟨⟨L, hnd, hL, hc⟩, -⟩ := isLeast_heldKarp d
    refine ⟨0 :: L.map fun i : Fin n => (i : ℕ) + 1, ?_,
      walkCost_succ_eq_tourLength x.dist L ▸ (hc ▸ h)⟩
    rw [hn]
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).2 fun v => ?_
    · exact List.nodup_cons.2 ⟨by simp, hnd.map fun i j h => Fin.ext (by simpa using h)⟩
    · simp only [List.mem_cons, List.mem_map, List.mem_range]
      refine ⟨?_, fun hv => ?_⟩
      · rintro (rfl | ⟨i, -, rfl⟩) <;> omega
      · rcases v with _ | v
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨v, by omega⟩, List.mem_toFinset.1 (hL.symm ▸ Finset.mem_univ _), rfl⟩

/-- Decide `TSP` by the Bellman–Held–Karp algorithm [HeldKarp1962]: run `heldKarp` on the
distance matrix and compare the optimal tour length with the budget. The empty matrix is a
yes-instance, witnessed by the empty tour. -/
@[expose] def heldKarpDecide (x : TSPInstance) : Bool :=
  match x.dist.length with
  | 0 => true
  | n + 1 => decide (heldKarp (fun i j : Fin (n + 1) => dist x.dist i j) ≤ x.bound)

/-- `heldKarpDecide` decides `TSP`. -/
theorem heldKarpDecide_eq_true_iff (x : TSPInstance) :
    heldKarpDecide x = true ↔ x ∈ TSP := by
  unfold heldKarpDecide
  split
  · rename_i h
    exact iff_of_true rfl ⟨[], by simp [h],
      by simp [tourLength]⟩
  · rename_i n h
    exact decide_eq_true_iff.trans (mem_TSP_iff_heldKarp_le h).symm

/-! ## Multi-tape Turing-machine exponential-time realization -/

section TuringRealization

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev Row := List (Option ℕ)

private abbrev encRow : Row ↪ List Bool := encList (encSilentOption encNat)

private def optMin (a b : Option ℕ) : Option ℕ :=
  match a, b with
  | none, b => b
  | a, none => a
  | some x, some y => some (min x y)

private def relaxRow (distRow : List ℕ) (u : Option ℕ) (r : Row) : Row :=
  match u with
  | none => r
  | some base =>
      r.zipIdx.map fun p => optMin p.1 (some (base + distRow.getD p.2 0))

private theorem length_relaxRow (distRow : List ℕ) (u : Option ℕ) (r : Row) :
    (relaxRow distRow u r).length = r.length := by
  cases u <;> simp [relaxRow]

private theorem getElem?_relaxRow (distRow : List ℕ) (u : Option ℕ) (r : Row) (t : ℕ) :
    (relaxRow distRow u r)[t]? =
      match u with
      | none => r[t]?
      | some base => r[t]?.map fun cur => optMin cur (some (base + distRow.getD t 0)) := by
  cases u with
  | none => rfl
  | some base =>
    dsimp [relaxRow]
    by_cases ht : t < r.length
    · rw [List.getElem?_eq_getElem (by simpa using ht), List.getElem_map, List.getElem_zipIdx,
        List.getElem?_eq_getElem ht, Option.map_some, Nat.zero_add]
    · have ht' : r.length ≤ t := Nat.le_of_not_lt ht
      rw [List.getElem?_eq_none (by simpa using ht'), List.getElem?_eq_none ht', Option.map_none]

private theorem getD_relaxRow (distRow : List ℕ) (u : Option ℕ) (r : Row) {t : ℕ}
    (ht : t < r.length) :
    (relaxRow distRow u r).getD t none =
      match u with
      | none => r.getD t none
      | some base => optMin (r.getD t none) (some (base + distRow.getD t 0)) := by
  rw [List.getD_eq_getElem?_getD, getElem?_relaxRow, List.getD_eq_getElem?_getD]
  cases u with
  | none => rfl
  | some base =>
    dsimp only
    rw [List.getElem?_eq_getElem ht, Option.map_some, Option.getD_some,
      List.getD_eq_getElem _ _ ht]

private abbrev evens {α : Type*} : List α → List α := Turing.MultiTapeTM.streamEvens

private abbrev passOddsList {α : Type*} (f : α → α → α) : List α → List α :=
  Turing.MultiTapeTM.pairAdjacent f

private def passStep {α : Type*} (f : α → α → α) (L : List α) : List α :=
  evens L ++ passOddsList f L

private def interleave {α : Type*} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: interleave ys xs
termination_by xs ys => xs.length + ys.length
decreasing_by
  simp_wf
  omega

private theorem length_interleave {α : Type*} (xs ys : List α) :
    (interleave xs ys).length = xs.length + ys.length := by
  fun_induction interleave xs ys <;> simp [*]
  omega

private theorem mem_interleave {α : Type*} {xs ys : List α} {z : α} :
    z ∈ interleave xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  fun_induction interleave xs ys <;> simp [*]
  tauto

private theorem evens_interleave {α : Type*} (xs ys : List α) (h : xs.length = ys.length) :
    evens (interleave xs ys) = xs := by
  induction xs generalizing ys <;> cases ys <;> simp_all [interleave, evens, streamEvens]

private theorem passOddsList_interleave {α : Type*} (f : α → α → α) (xs ys : List α)
    (h : xs.length = ys.length) :
    passOddsList f (interleave xs ys) = List.zipWith f xs ys := by
  induction xs generalizing ys <;> cases ys <;> simp_all [interleave, passOddsList, pairAdjacent]

private theorem interleave_append {α : Type*} (xs₁ ys₁ xs₂ ys₂ : List α)
    (h : xs₁.length = ys₁.length) :
    interleave xs₁ ys₁ ++ interleave xs₂ ys₂ = interleave (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction xs₁ generalizing ys₁ <;> cases ys₁ <;> simp_all [interleave]

private def tabulateLSB {α : Type*} : ℕ → (List Bool → α) → List α
  | 0, f => [f []]
  | m + 1, f => interleave (tabulateLSB m (fun bs => f (false :: bs)))
      (tabulateLSB m (fun bs => f (true :: bs)))

private theorem length_tabulateLSB {α : Type*} (m : ℕ) (f : List Bool → α) :
    (tabulateLSB m f).length = 2 ^ m := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    simp only [tabulateLSB, length_interleave, ih, pow_succ]
    omega

private theorem tabulateLSB_congr {α : Type*} {m : ℕ} {f g : List Bool → α}
    (h : ∀ bs, bs.length = m → f bs = g bs) :
    tabulateLSB m f = tabulateLSB m g := by
  induction m generalizing f g with
  | zero => simp [tabulateLSB, h [] rfl]
  | succ m ih =>
    simp only [tabulateLSB]
    congr 1
    · exact ih fun bs hbs => h (false :: bs) (by simp [hbs])
    · exact ih fun bs hbs => h (true :: bs) (by simp [hbs])

private theorem zipWith_tabulateLSB {α : Type*} (m : ℕ) (f : α → α → α)
    (g₁ g₂ : List Bool → α) :
    List.zipWith f (tabulateLSB m g₁) (tabulateLSB m g₂) =
      tabulateLSB m fun bs => f (g₁ bs) (g₂ bs) := by
  induction m generalizing g₁ g₂ with
  | zero => rfl
  | succ m ih =>
    have key : ∀ (a₁ b₁ a₂ b₂ : List α), a₁.length = b₁.length → a₂.length = b₂.length →
        a₁.length = a₂.length →
        List.zipWith f (interleave a₁ b₁) (interleave a₂ b₂) =
          interleave (List.zipWith f a₁ a₂) (List.zipWith f b₁ b₂) := by
      intro a₁ b₁ a₂ b₂ h1 h2 h12
      induction a₁ generalizing b₁ a₂ b₂ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
        simp only [List.length_cons, List.length_nil] at h1 h2 h12 <;> try omega
      · simp [interleave]
      · simp only [interleave, List.zipWith_cons_cons, List.cons.injEq, true_and]
        apply_assumption <;> omega
    rw [tabulateLSB, tabulateLSB, tabulateLSB,
      key _ _ _ _ (by simp [length_tabulateLSB])
        (by simp [length_tabulateLSB])
        (by simp [length_tabulateLSB]), ih, ih]

private theorem tabulateLSB_append_eq {α : Type*} (m : ℕ) (g : List Bool → α) :
    tabulateLSB m (fun bs => g (bs ++ [false])) ++
        tabulateLSB m (fun bs => g (bs ++ [true])) =
      tabulateLSB (m + 1) g := by
  induction m generalizing g with
  | zero => simp [tabulateLSB, interleave]
  | succ m ih =>
    rw [tabulateLSB, tabulateLSB, interleave_append _ _ _ _ (by simp [length_tabulateLSB])]
    simp only [List.cons_append]
    rw [ih (fun bs => g (false :: bs)), ih (fun bs => g (true :: bs))]
    rfl

private theorem getLast?_interleave {α : Type*} (xs ys : List α)
    (h : xs.length = ys.length) (hne : ys ≠ []) :
    (interleave xs ys).getLast? = ys.getLast? := by
  match xs, ys with
  | _, [] => exact absurd rfl hne
  | [], _ :: _ | [_], _ :: _ :: _ | _ :: _ :: _, [_] => simp at h
  | [_], [_] => simp [interleave]
  | _ :: x' :: xs', _ :: y' :: ys' =>
    have hlen : (x' :: xs').length = (y' :: ys').length := by
      simp only [List.length_cons] at h ⊢; omega
    simpa [interleave] using getLast?_interleave (x' :: xs') (y' :: ys') hlen (List.cons_ne_nil _ _)

private theorem getLast?_tabulateLSB {α : Type*} (m : ℕ) (g : List Bool → α) :
    (tabulateLSB m g).getLast? = some (g (List.replicate m true)) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [tabulateLSB, getLast?_interleave _ _ (by simp [length_tabulateLSB])
      (by intro he; have := congrArg List.length he; simp [length_tabulateLSB] at this),
      ih fun bs => g (true :: bs), List.replicate_succ]

private theorem foldl_last_eq_getLast?_getD {α : Type*} (L : List α) (d : α) :
    L.foldl (fun _ x => x) d = L.getLast?.getD d := by
  induction L generalizing d with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t => simp [ih, List.getLast?_eq_some_getLast]

private theorem foldl_last_tabulateLSB {α : Type*} (m : ℕ) (g : List Bool → α) (d : α) :
    (tabulateLSB m g).foldl (fun _ x => x) d = g (List.replicate m true) := by
  rw [foldl_last_eq_getLast?_getD, getLast?_tabulateLSB, Option.getD_some]

private def setOfBits (n : ℕ) (bs : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun j => bs.getD j.val false = true

private theorem setOfBits_replicate_true (n : ℕ) :
    setOfBits n (List.replicate n true) = Finset.univ := by
  ext j
  simp [setOfBits]

private theorem setOfBits_replicate_false (n : ℕ) :
    setOfBits n (List.replicate n false) = ∅ := by
  ext j
  simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_replicate]
  decide

private theorem rotate_cons_rotate_sub {α : Type*} {n i : ℕ} (hi : i < n) (b : α)
    (r : List α) (hr : r.length + 1 = n) :
    (r ++ [b]).rotate (n - (i + 1)) = (b :: r).rotate (n - i) := by
  have h1 : r ++ [b] = (b :: r).rotate 1 := by simp [List.rotate_cons_succ]
  rw [h1, List.rotate_rotate]
  congr 1
  omega

private theorem getD_rotate_cons {n i : ℕ} (hi : i < n) (b : Bool)
    (r : List Bool) (hr : r.length + 1 = n) (d : Bool) (j : Fin n) :
    ((b :: r).rotate (n - i)).getD j.val d =
      if j.val = i then b else ((false :: r).rotate (n - i)).getD j.val d := by
  have hlen : (b :: r).length = n := by simp [hr]
  have hlenf : (false :: r).length = n := by simp [hr]
  have hj : j.val < ((b :: r).rotate (n - i)).length := by
    rw [List.length_rotate, hlen]; exact j.isLt
  have hjf : j.val < ((false :: r).rotate (n - i)).length := by
    rw [List.length_rotate, hlenf]; exact j.isLt
  rw [List.getD_eq_getElem _ _ hj, List.getElem_rotate]
  by_cases hji : j.val = i
  · subst hji
    simp only [hlen, Nat.add_sub_of_le j.isLt.le, Nat.mod_self, List.getElem_cons_zero, ↓reduceIte]
  · rw [ite_eq_right hji, List.getD_eq_getElem _ _ hjf, List.getElem_rotate]
    have hnz : (j.val + (n - i)) % n ≠ 0 := by
      intro h0
      rcases Nat.lt_or_ge j.val i with hlt | hgt
      · have hsum : j.val + (n - i) < n := by omega
        rw [Nat.mod_eq_of_lt hsum] at h0
        omega
      · have hlt' : i < j.val := Nat.lt_of_le_of_ne hgt (Ne.symm hji)
        have hsum : j.val + (n - i) = (j.val - i) + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
        omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hnz
    simp only [hlen, hlenf, hk, List.getElem_cons_succ]

private theorem setOfBits_rotate_true {n i : ℕ} (hi : i < n) (r : List Bool)
    (hr : r.length + 1 = n) :
    setOfBits n ((true :: r).rotate (n - i)) =
      insert ⟨i, hi⟩ (setOfBits n ((false :: r).rotate (n - i))) := by
  ext j
  simp only [setOfBits, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.ext_iff, getD_rotate_cons hi true r hr false j]
  by_cases hji : j.val = i <;> simp [hji]

private theorem setOfBits_rotate_true_erase {n i : ℕ} (hi : i < n) (r : List Bool)
    (hr : r.length + 1 = n) :
    (setOfBits n ((true :: r).rotate (n - i))).erase ⟨i, hi⟩ =
      setOfBits n ((false :: r).rotate (n - i)) := by
  rw [setOfBits_rotate_true hi r hr, Finset.erase_insert]
  simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and,
    getD_rotate_cons hi false r hr false ⟨i, hi⟩, ↓reduceIte, Bool.false_eq_true, not_false_eq_true]

private theorem passStep_tabulateLSB_rotate {n i : ℕ} (hn : 0 < n) (hi : i < n)
    (f : Row → Row → Row) (G : Finset (Fin n) → Row) :
    passStep f (tabulateLSB n fun bs => G (setOfBits n (bs.rotate (n - i)))) =
      tabulateLSB n fun bs =>
        let S := setOfBits n (bs.rotate (n - (i + 1)))
        if ⟨i, hi⟩ ∈ S then f (G (S.erase ⟨i, hi⟩)) (G S) else G S := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [passStep, tabulateLSB,
    evens_interleave _ _ (by simp [length_tabulateLSB]),
    passOddsList_interleave _ _ _ (by simp [length_tabulateLSB]),
    zipWith_tabulateLSB, ← tabulateLSB_append_eq]
  refine congrArg₂ (· ++ ·) (tabulateLSB_congr fun r hr => ?_) (tabulateLSB_congr fun r hr => ?_)
  · rw [rotate_cons_rotate_sub hi false r (by omega)]
    have hnot : (⟨i, hi⟩ : Fin (m + 1)) ∉ setOfBits (m + 1) ((false :: r).rotate (m + 1 - i)) := by
      simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and,
        getD_rotate_cons hi false r (by omega) false ⟨i, hi⟩, ↓reduceIte, Bool.false_eq_true,
        not_false_eq_true]
    simp [hnot]
  · rw [rotate_cons_rotate_sub hi true r (by omega)]
    have hmem : (⟨i, hi⟩ : Fin (m + 1)) ∈ setOfBits (m + 1) ((true :: r).rotate (m + 1 - i)) := by
      simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and,
        getD_rotate_cons hi true r (by omega) false ⟨i, hi⟩, ↓reduceIte]
    simp [hmem, setOfBits_rotate_true_erase hi r (by omega)]

/-! ### Streaming list-pass combinator and DP correctness -/

/-- Parameters for one odd-entry relaxation pass: the active distance row and vertex index. -/
private structure OddParams where
  /-- Distance matrix row for `vertex + 1`. -/
  row : List ℕ
  /-- Active city index (zero-based among non-start cities). -/
  vertex : ℕ

/-- Frame the binary distance row before the unary vertex index. -/
private enc_structure encOddParams : OddParams where
  row : (encList encNat),
  vertex : encUnary

private theorem computableInPolyTime_optMin :
    ComputableInPolyTime (fun p : Option ℕ × Option ℕ => optMin p.1 p.2)
      (encProd (encSilentOption encNat) (encSilentOption encNat)) (encSilentOption encNat) := by
  have heq : (fun p : Option ℕ × Option ℕ => optMin p.1 p.2) = fun p =>
      p.1.elim p.2 fun x => p.2.elim (some x) fun y => some (if x ≤ y then x else y) := by
    funext ⟨a, b⟩
    cases a <;> cases b <;> simp [optMin, Nat.min_def]
  rw [heq]
  polytime

private theorem computableInPolyTime_relaxRow :
    ComputableInPolyTime (fun p : (List ℕ × Option ℕ) × Row => relaxRow p.1.1 p.1.2 p.2)
      (encProd (encProd (encList encNat) (encSilentOption encNat)) encRow) encRow := by
  have heq : (fun p : (List ℕ × Option ℕ) × Row => relaxRow p.1.1 p.1.2 p.2) = fun p =>
      p.1.2.elim p.2 fun base => p.2.zipIdx.map fun q =>
        optMin q.1 (some (base + p.1.1.getD q.2 0)) := by
    funext ⟨⟨d, u⟩, r⟩
    cases u <;> rfl
  rw [heq]
  have _ := computableInPolyTime_optMin
  polytime [encRow]

private theorem computableInO_passOdds :
    ∃ d, ComputableInOWithOutput
      (fun p : OddParams × List Row =>
        passOddsList (fun r₀ r₁ => relaxRow p.1.row (r₀.getD (p.1.vertex + 1) none) r₁) p.2)
      (encProd encOddParams (encList encRow)) (encList encRow)
      (fun p => (encProd encOddParams (encList encRow) p).length +
        (p.2.length + 1) *
          ((encOddParams p.1).length + listMax (fun r => (encRow r).length) p.2 + 1) ^ d)
      (fun p => (encProd encOddParams (encList encRow) p).length +
        (p.2.length + 1) *
          ((encOddParams p.1).length + listMax (fun r => (encRow r).length) p.2 + 1) ^ d) := by
  have hstep : ComputableInPolyTime
      (fun q : (OddParams × Row) × Row =>
        relaxRow q.1.1.row (q.1.2.getD (q.1.1.vertex + 1) none) q.2)
      (encProd (encProd encOddParams encRow) encRow) encRow := by
    have _ := computableInPolyTime_relaxRow
    polytime
  exact ComputableInOWithOutput.streamPairAdjacentWith
    (f := fun (p : OddParams) r₀ r₁ => relaxRow p.row (r₀.getD (p.vertex + 1) none) r₁) hstep

private theorem length_encRow_foldl_last_le (L : List Row) (acc : Row) :
    (encRow (L.foldl (fun _ r => r) acc)).length ≤
      max (encRow acc).length (listMax (fun r => (encRow r).length) L) := by
  rw [foldl_last_eq_getLast?_getD]
  cases h : L.getLast? with
  | none => exact le_max_left _ _
  | some r =>
    exact (le_listMax (f := fun r => (encRow r).length) (List.mem_of_getLast? h)).trans
      (le_max_right _ _)

private theorem computableInO_lastRowHead :
    ∃ d,
      ComputableInOWithOutput (fun L : List Row => ((L.foldl (fun _ r => r) []).headD none).getD 0)
      (encList encRow) encNat
      (fun L => (encList encRow L).length +
        (L.length + 1) * (listMax (fun r => (encRow r).length) L + 1) ^ d)
      (fun L => (encList encRow L).length +
        (listMax (fun r => (encRow r).length) L + 1) ^ d) := by
  let lMax : Row × List Row → ℕ :=
    fun p => max (encRow p.1).length (listMax (fun r => (encRow r).length) p.2)
  have hfin : ComputableInPolyTime (fun r : Row => (r.headD none).getD 0) encRow encNat := by
    polytime [encRow]
  obtain ⟨d, hsf⟩ := ComputableInOWithOutput.streamFold_pair_final (encA := encRow) (encS := encRow)
    (encOut := encNat) (next := Prod.snd) (finish := fun r : Row => (r.headD none).getD 0)
    (by fun_prop) hfin (lMax := lMax)
    (fun p j _ => (length_encRow_foldl_last_le (p.2.take j) p.1).trans
      (max_le_max_left _ (listMax_le fun r hr =>
        le_listMax (f := fun r => (encRow r).length) (List.take_subset j p.2 hr))))
    (fun p j hj => (le_listMax (f := fun r => (encRow r).length) (List.getElem_mem hj)).trans
      (le_max_right _ _))
  have hwrap : ComputableInOWithOutput (fun L : List Row => (([] : Row), L))
      (encList encRow) (encProd encRow (encList encRow))
      (fun L => (encList encRow L).length) (fun L => (encList encRow L).length) :=
    ((ComputableInOWithOutput.constZero ([] : Row)).prod ComputableInOWithOutput.id').weaken
      (by bigO) (by bigO)
  refine ⟨d, (hsf.comp hwrap).mono_le (fun L => ?_) (fun L => ?_)⟩
  all_goals simp [lMax, encRow]

/-! ### Full DP iteration and semantic equivalence -/

private def row0 (D : List (List ℕ)) : Row :=
  (List.range D.length).map fun t => some (dist D 0 t)

private def noneRow (len : ℕ) : Row :=
  List.replicate len none

private def doubleStep (p : List Row × List Row) : List Row × List Row :=
  (p.1 ++ p.2, p.2 ++ p.2)

private def initTable (D : List (List ℕ)) : List Row :=
  (doubleStep^[D.length - 1] ([row0 D], [noneRow D.length])).1

private theorem iterate_doubleStep (a b : Row) (k : ℕ) :
    (doubleStep^[k] ([a], [b])).1 = [a] ++ List.replicate (2 ^ k - 1) b ∧
      (doubleStep^[k] ([a], [b])).2 = List.replicate (2 ^ k) b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', doubleStep]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    refine ⟨?_, ?_⟩
    · have hlen : 2 ^ k - 1 + 2 ^ k = 2 ^ (k + 1) - 1 := by
        rw [Nat.pow_succ, Nat.mul_two]
        omega
      rw [ih.1, ih.2, List.append_assoc, ← List.replicate_add, hlen]
    · rw [ih.2, ← List.replicate_add, Nat.pow_succ, Nat.mul_two]

private theorem interleave_replicate {α : Type*} (m : ℕ) (b : α) :
    interleave (List.replicate m b) (List.replicate m b) = List.replicate (2 * m) b := by
  induction m with
  | zero => simp [interleave]
  | succ m ih =>
    rw [List.replicate_succ, interleave, interleave, ih,
      show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]

private theorem tabulateLSB_eq_single_false (a b : Row) (n : ℕ) :
    tabulateLSB n (fun bs => if bs = List.replicate n false then a else b) =
      [a] ++ List.replicate (2 ^ n - 1) b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tabulateLSB]
    have h1 : tabulateLSB n
        (fun bs => if false :: bs = List.replicate (n + 1) false then a else b) =
        [a] ++ List.replicate (2 ^ n - 1) b := by
      simpa [List.replicate_succ] using ih
    have h2 : tabulateLSB n
        (fun bs => if true :: bs = List.replicate (n + 1) false then a else b) =
        List.replicate (2 ^ n) b := by
      have hconst : tabulateLSB n
          (fun bs => if true :: bs = List.replicate (n + 1) false then a else b) =
          tabulateLSB n (fun _ => b) :=
        tabulateLSB_congr fun bs _ => by simp [List.replicate_succ]
      rw [hconst]
      clear h1 hconst ih
      induction n with
      | zero => rfl
      | succ k ihk =>
        rw [tabulateLSB, ihk, interleave_replicate, Nat.pow_succ, Nat.mul_comm]
    rw [h1, h2]
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    obtain ⟨p, hp⟩ : ∃ p, 2 ^ n = p + 1 := ⟨2 ^ n - 1, by omega⟩
    rw [hp, show p + 1 - 1 = p by omega, List.replicate_succ, List.singleton_append, interleave,
      interleave, interleave_replicate, pow_succ, hp, show (p + 1) * 2 = (2 * p + 1) + 1 by omega,
      Nat.add_sub_cancel, List.replicate_succ]
    rfl

/-- Distance matrix and active pass-vertex counter retained across Held–Karp passes. -/
private structure HKParam where
  /-- Distance matrix of the TSP instance. -/
  dist : List (List ℕ)
  /-- Current pass vertex index modulo `n`. -/
  vertex : ℕ

/-- Frame the binary distance matrix before the unary vertex counter. -/
private enc_structure encHKParam : HKParam where
  dist : (encList (encList encNat)),
  vertex : encUnary

/-- Full Held–Karp streaming-loop state pairing fixed/counter parameters with the DP table. -/
private structure HKState where
  /-- Distance matrix and active vertex counter. -/
  param : HKParam
  /-- Current DP table of `2 ^ n` subset rows. -/
  table : List Row

private instance : Inhabited HKState := ⟨⟨[], 0⟩, []⟩

/-- Frame the loop parameter header before the encoded DP table. -/
private enc_structure encHKState : HKState where
  param : encHKParam,
  table : (encList encRow)

private def hkInit (x : TSPInstance) : HKState :=
  ⟨⟨x.dist, 0⟩, initTable x.dist⟩

private def hkStep (st : HKState) : HKState :=
  let D := st.param.dist
  let i := st.param.vertex
  let L := st.table
  let n := D.length - 1
  let iNext := if i + 1 = n then 0 else i + 1
  let row := D.getD (i + 1) []
  let LNext := evens L ++ passOddsList (fun r₀ r₁ => relaxRow row (r₀.getD (i + 1) none) r₁) L
  ⟨⟨D, iNext⟩, LNext⟩

private def tmOptCost (x : TSPInstance) : ℕ :=
  let n := x.dist.length - 1
  let fin := (hkStep^[n * n] (hkInit x)).table
  let last := fin.foldl (fun _ r => r) []
  (last.headD none).getD 0

private def tmDecide (x : TSPInstance) : Bool :=
  match x.dist.length with
  | 0 => true
  | _ + 1 => decide (tmOptCost x ≤ x.bound)

private def maxDist (D : List (List ℕ)) : ℕ :=
  listMax (listMax id) D

private theorem dist_le_maxDist (D : List (List ℕ)) (i j : ℕ) :
    dist D i j ≤ maxDist D := by
  unfold dist maxDist
  simp_rw [List.getD_eq_getElem?_getD]
  rcases h1 : D[i]? with _ | row
  · simp
  · simp only [Option.getD_some]
    rcases h2 : row[j]? with _ | a
    · simp
    · simp only [Option.getD_some]
      exact (le_listMax (f := id) (List.mem_of_getElem? h2)).trans
        (le_listMax (f := listMax id) (List.mem_of_getElem? h1))

private theorem maxDist_lt_two_pow (x : TSPInstance) :
    maxDist x.dist < 2 ^ (encTSP x).length := by
  suffices h : maxDist x.dist ≤ 2 ^ (encTSP x).length - 1 by
    have hpos : 0 < 2 ^ (encTSP x).length := Nat.two_pow_pos _
    omega
  refine listMax_le fun row hrow => listMax_le fun a ha => ?_
  have ha_len : (encNat a).length ≤ (encList encNat row).length :=
    length_le_encList_of_mem encNat ha
  have hr_len : (encList encNat row).length ≤ (encList (encList encNat) x.dist).length :=
    length_le_encList_of_mem (encList encNat) hrow
  have hx_len : (encList (encList encNat) x.dist).length ≤ (encTSP x).length :=
    encTSP_dist_length_le x
  have hlt : a < 2 ^ (encNat a).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.lt_size_self a
  exact Nat.le_sub_one_of_lt
    (hlt.trans_le (Nat.pow_le_pow_right (by decide) (ha_len.trans (hr_len.trans hx_len))))

private theorem walkCost_le_mul_maxDist (D : List (List ℕ)) {n : ℕ}
    (a : Fin (n + 1)) (L : List (Fin (n + 1))) (b : Fin (n + 1)) :
    walkCost (fun i j : Fin (n + 1) => dist D i j) a L b ≤ (L.length + 1) * maxDist D := by
  induction L generalizing a with
  | nil => simpa [walkCost] using dist_le_maxDist D a b
  | cons x L ih =>
    simp only [walkCost, List.length_cons]
    nlinarith only [dist_le_maxDist D a x, ih x]

private def ValidFun (D : List (List ℕ)) (n : ℕ) (G : Finset (Fin n) → Row) : Prop :=
  ∀ S : Finset (Fin n), (G S).length = n + 1 ∧
    ∀ t : Fin (n + 1), ∀ v, (G S).getD t.val none = some v →
      v ∈ walkCosts (fun i j : Fin (n + 1) => dist D i j) S t

private def StageComplete (D : List (List ℕ)) (n r : ℕ) (G : Finset (Fin n) → Row) : Prop :=
  ValidFun D n G ∧ ∀ S : Finset (Fin n), S.card ≤ r → ∀ t : Fin (n + 1),
    ∃ v, (G S).getD t.val none = some v ∧
      IsLeast (walkCosts (fun i j : Fin (n + 1) => dist D i j) S t) v

private theorem validFun_pass {D : List (List ℕ)} {n i : ℕ} (hi : i < n)
    {G : Finset (Fin n) → Row} (hG : ValidFun D n G) :
    let G' : Finset (Fin n) → Row := fun S =>
      if ⟨i, hi⟩ ∈ S then
        relaxRow (D.getD (i + 1) []) ((G (S.erase ⟨i, hi⟩)).getD (i + 1) none) (G S)
      else G S
    ValidFun D n G' ∧
      (∀ S : Finset (Fin n), ∀ t : ℕ, ∀ u, (G S).getD t none = some u →
        ∃ v, (G' S).getD t none = some v ∧ v ≤ u) ∧
      (∀ S : Finset (Fin n), ⟨i, hi⟩ ∈ S → ∀ t : Fin (n + 1), ∀ u,
        (G (S.erase ⟨i, hi⟩)).getD (i + 1) none = some u →
        ∃ v, (G' S).getD t.val none = some v ∧ v ≤ u + dist D (i + 1) t.val) := by
  intro G'
  refine ⟨fun S => ?_, fun S t u hu => ?_, fun S hmem t u hu => ?_⟩
  · by_cases hmem : (⟨i, hi⟩ : Fin n) ∈ S
    · simp only [G', hmem, ↓reduceIte]
      have hlenS := (hG S).1
      refine ⟨(length_relaxRow _ _ _).trans hlenS, fun t v hv => ?_⟩
      rw [getD_relaxRow _ _ _ (by rw [hlenS]; exact t.isLt)] at hv
      cases hu : (G (S.erase ⟨i, hi⟩)).getD (i + 1) none with
      | none =>
        rw [hu] at hv
        exact (hG S).2 t v hv
      | some u =>
        rw [hu] at hv
        obtain ⟨L', hnd', hL', hu_eq⟩ := (hG (S.erase ⟨i, hi⟩)).2 ⟨i + 1, by omega⟩ u hu
        have hcand_mem :
            u + (D.getD (i + 1) []).getD t.val 0 ∈
              walkCosts (fun i j : Fin (n + 1) => dist D i j) S t := by
          refine ⟨L' ++ [⟨i, hi⟩], ?_, ?_, ?_⟩
          · refine List.nodup_append.2 ⟨hnd', List.nodup_singleton _, fun x hx y hy he => ?_⟩
            rw [List.mem_singleton] at hy
            subst hy he
            have hxS : ⟨i, hi⟩ ∈ S.erase ⟨i, hi⟩ := hL' ▸ (List.mem_toFinset.2 hx)
            exact (Finset.notMem_erase _ S) hxS
          · rw [List.toFinset_append, hL', List.toFinset_cons, List.toFinset_nil, Finset.union_comm,
              Finset.insert_union, Finset.empty_union, Finset.insert_erase hmem]
          · simp only [List.map_append, List.map_cons, List.map_nil, walkCost_append_singleton,
              Fin.val_succ, dist]
            exact congrArg (· + (D.getD (i + 1) []).getD t.val 0) hu_eq
        cases hcur : (G S).getD t.val none with
        | none =>
          rw [hcur] at hv
          exact Option.some.inj hv ▸ hcand_mem
        | some cur =>
          rw [hcur] at hv
          obtain rfl := Option.some.inj hv
          rcases min_cases cur (u + (D.getD (i + 1) []).getD t.val 0) with ⟨he, -⟩ | ⟨he, -⟩
          · exact he.symm ▸ (hG S).2 t cur hcur
          · exact he.symm ▸ hcand_mem
    · simp only [G', hmem, ↓reduceIte]
      exact hG S
  · by_cases hmem : (⟨i, hi⟩ : Fin n) ∈ S
    · simp only [G', hmem, ↓reduceIte]
      by_cases ht : t < (G S).length
      · rw [getD_relaxRow _ _ _ ht, hu]
        cases hprev : (G (S.erase ⟨i, hi⟩)).getD (i + 1) none with
        | none => exact ⟨u, rfl, le_rfl⟩
        | some b =>
          simp only [optMin]
          exact ⟨min u (b + (D.getD (i + 1) []).getD t 0), rfl, min_le_left _ _⟩
      · have hlen := (hG S).1
        rw [List.getD_eq_default _ _ (by omega)] at hu
        cases hu
    · simp only [G', hmem, ↓reduceIte]
      exact ⟨u, hu, le_rfl⟩
  · simp only [G', hmem, ↓reduceIte]
    rw [getD_relaxRow _ _ _ (by rw [(hG S).1]; exact t.isLt), hu]
    cases hcur : (G S).getD t.val none with
    | none => exact ⟨u + dist D (i + 1) t.val, rfl, le_rfl⟩
    | some c => exact ⟨min c (u + dist D (i + 1) t.val), rfl, min_le_right _ _⟩

private theorem stage_correct {D : List (List ℕ)} {n : ℕ} (hn : 0 < n) (r : ℕ)
    (G₀ : Finset (Fin n) → Row) (hG₀ : StageComplete D n r G₀) :
    let step : ℕ × List Row → ℕ × List Row := fun q =>
      (q.1 + 1, passStep (fun r₀ r₁ => relaxRow (D.getD (q.1 + 1) []) (r₀.getD (q.1 + 1) none) r₁)
        q.2)
    ∀ i ≤ n, ∃ G : Finset (Fin n) → Row,
      (step^[i] (0, tabulateLSB n fun bs => G₀ (setOfBits n bs))).1 = i ∧
      (step^[i] (0, tabulateLSB n fun bs => G₀ (setOfBits n bs))).2 =
        tabulateLSB n (fun bs => G (setOfBits n (bs.rotate (n - i)))) ∧
      ValidFun D n G ∧
      (∀ S : Finset (Fin n), ∀ t : ℕ, ∀ u, (G₀ S).getD t none = some u →
        ∃ v, (G S).getD t none = some v ∧ v ≤ u) ∧
      (∀ j < i, ∀ (hj : j < n), ∀ S : Finset (Fin n), ⟨j, hj⟩ ∈ S →
        (S.erase ⟨j, hj⟩).card ≤ r → ∀ t : Fin (n + 1),
          ∃ v, (G S).getD t.val none = some v ∧
            ∀ u, (G₀ (S.erase ⟨j, hj⟩)).getD (j + 1) none = some u →
              v ≤ u + dist D (j + 1) t.val) := by
  intro step i hi
  induction i with
  | zero =>
    refine ⟨G₀, rfl, ?_, hG₀.1, fun S t u hu => ⟨u, hu, le_rfl⟩, fun j hj => absurd hj (by omega)⟩
    refine tabulateLSB_congr fun bs hbs => ?_
    rw [Nat.sub_zero, show bs.rotate n = bs from by rw [← hbs, List.rotate_length]]
  | succ i ih =>
    obtain ⟨G, hfst, hsnd, hVG, hmono, hdone⟩ := ih (by omega)
    let G' : Finset (Fin n) → Row := fun S =>
      if ⟨i, hi⟩ ∈ S then
        relaxRow (D.getD (i + 1) []) ((G (S.erase ⟨i, hi⟩)).getD (i + 1) none) (G S)
      else G S
    obtain ⟨hVG', hstep_mono, hstep_relax⟩ := validFun_pass hi hVG
    rw [Function.iterate_succ_apply']
    dsimp only [step]
    rw [hfst, hsnd]
    refine ⟨G', rfl, passStep_tabulateLSB_rotate hn hi _ G, hVG',
      fun S t u hu => ?_, fun j hj hjn S hS hcard t => ?_⟩
    · obtain ⟨v₁, hv₁, hle₁⟩ := hmono S t u hu
      obtain ⟨v₂, hv₂, hle₂⟩ := hstep_mono S t v₁ hv₁
      exact ⟨v₂, hv₂, hle₂.trans hle₁⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hj) with hjlt | rfl
      · obtain ⟨v₁, hv₁, hle₁⟩ := hdone j hjlt hjn S hS hcard t
        obtain ⟨v₂, hv₂, hle₂⟩ := hstep_mono S t.val v₁ hv₁
        exact ⟨v₂, hv₂, fun u hu => (hle₂).trans (hle₁ u hu)⟩
      · obtain ⟨u₀, hu₀, -⟩ := hG₀.2 (S.erase ⟨j, hjn⟩) hcard ⟨j + 1, by omega⟩
        obtain ⟨u₁, hu₁, hle₁⟩ := hmono (S.erase ⟨j, hjn⟩) (j + 1) u₀ hu₀
        obtain ⟨v₂, hv₂, hle₂⟩ := hstep_relax S hS t u₁ hu₁
        refine ⟨v₂, hv₂, fun u hu => ?_⟩
        rw [Fin.val_mk, hu] at hu₀
        cases hu₀
        exact hle₂.trans (Nat.add_le_add_right hle₁ _)

private theorem stage_complete_succ {D : List (List ℕ)} {n r : ℕ} (_hn : 0 < n)
    (G₀ : Finset (Fin n) → Row) (hG₀ : StageComplete D n r G₀)
    (G_end : Finset (Fin n) → Row) (hVG : ValidFun D n G_end)
    (hmono : ∀ S : Finset (Fin n), ∀ t : ℕ, ∀ u, (G₀ S).getD t none = some u →
      ∃ v, (G_end S).getD t none = some v ∧ v ≤ u)
    (hdone : ∀ j < n, ∀ (hj : j < n), ∀ S : Finset (Fin n), ⟨j, hj⟩ ∈ S →
      (S.erase ⟨j, hj⟩).card ≤ r → ∀ t : Fin (n + 1),
        ∃ v, (G_end S).getD t.val none = some v ∧
          ∀ u, (G₀ (S.erase ⟨j, hj⟩)).getD (j + 1) none = some u → v ≤ u + dist D (j + 1) t.val) :
    StageComplete D n (r + 1) G_end := by
  refine ⟨hVG, fun S hS t => ?_⟩
  rcases Nat.lt_or_eq_of_le hS with hlt | heq
  · obtain ⟨u, hu, hu_least⟩ := hG₀.2 S (Nat.lt_succ_iff.1 hlt) t
    obtain ⟨v, hv, hvu⟩ := hmono S t.val u hu
    refine ⟨v, hv, (hVG S).2 t v hv, fun w hw => (hvu.trans (hu_least.2 hw))⟩
  · have hpos : 0 < S.card := by omega
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.1 hpos
    have hcard_er : (S.erase a₀).card ≤ r := by simp [Finset.card_erase_of_mem ha₀, heq]
    obtain ⟨v, hv, hle_v⟩ := hdone a₀.val a₀.isLt a₀.isLt S ha₀ hcard_er t
    refine ⟨v, hv, (hVG S).2 t v hv, fun w hw => ?_⟩
    obtain ⟨L, hLnd, hLset, rfl⟩ := hw
    have hLne : L ≠ [] := by
      rintro rfl
      simp [← hLset] at hpos
    let L' := L.dropLast
    let j := L.getLast hLne
    have hLsplit : L = L' ++ [j] := (List.dropLast_append_getLast hLne).symm
    have hnd_split : (L' ++ [j]).Nodup := hLsplit ▸ hLnd
    have hj_mem : j ∈ S := hLset ▸ List.mem_toFinset.2 (List.getLast_mem hLne)
    have hnd' : L'.Nodup := (List.nodup_append.1 hnd_split).1
    have hj_nmem : j ∉ L' := fun h =>
      (List.nodup_append.1 hnd_split).2.2 j h j List.mem_cons_self rfl
    have hL'_set : L'.toFinset = S.erase j := by
      rw [← hLset, hLsplit, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        Finset.union_comm, Finset.insert_union, Finset.empty_union,
        Finset.erase_insert (mt List.mem_toFinset.1 hj_nmem)]
    have hcard_er' : (S.erase j).card ≤ r := by simp [Finset.card_erase_of_mem hj_mem, heq]
    obtain ⟨u, hu, hu_least⟩ := hG₀.2 (S.erase j) hcard_er' j.succ
    obtain ⟨v', hv', hle_v'⟩ := hdone j.val j.isLt j.isLt S hj_mem hcard_er' t
    rw [hv] at hv'
    obtain rfl := Option.some.inj hv'
    have hu_le : u ≤ walkCost (fun a b : Fin (n + 1) => dist D a b) 0 (L'.map Fin.succ) j.succ :=
      hu_least.2 ⟨L', hnd', hL'_set, rfl⟩
    have hwc : walkCost (fun a b : Fin (n + 1) => dist D a b) 0 (L.map Fin.succ) t =
        walkCost (fun a b : Fin (n + 1) => dist D a b) 0 (L'.map Fin.succ) j.succ +
          dist D (j.val + 1) t.val := by
      conv_lhs => rw [hLsplit]
      simp [List.map_append, walkCost_append_singleton]
    rw [hwc]
    exact (hle_v' u hu).trans (Nat.add_le_add_right hu_le _)

private theorem hkStep_invariant (x : TSPInstance) {n : ℕ} (hn_eq : x.dist.length = n + 1) :
    (∃ G_end : Finset (Fin n) → Row,
      (hkStep^[n * n] (hkInit x)).table = tabulateLSB n (fun bs => G_end (setOfBits n bs)) ∧
      StageComplete x.dist n n G_end) ∧
    (∀ k ≤ n * n, ∃ G : Finset (Fin n) → Row,
      (hkStep^[k] (hkInit x)).param = ⟨x.dist, k % n⟩ ∧
      (hkStep^[k] (hkInit x)).table =
        tabulateLSB n (fun bs => G (setOfBits n (bs.rotate (n - k % n)))) ∧
      ValidFun x.dist n G) := by
  let G₀ : Finset (Fin n) → Row := fun S => if S = ∅ then row0 x.dist else noneRow (n + 1)
  have hrow0 (t : Fin (n + 1)) :
      (row0 x.dist).getD t.val none = some (dist x.dist 0 t.val) := by
    have ht_lt : t.val < x.dist.length := by rw [hn_eq]; exact t.isLt
    simp only [row0, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht_lt,
      Option.map_some, Option.getD_some]
  have hStage0 : StageComplete x.dist n 0 G₀ := by
    refine ⟨fun S => ⟨by by_cases hS : S = ∅ <;> simp [G₀, hS, row0, noneRow, hn_eq],
      fun t v hv => ?_⟩, fun S hS t => ?_⟩
    · by_cases hS : S = ∅
      · subst hS
        simp only [G₀, ↓reduceIte, hrow0] at hv
        obtain rfl := Option.some.inj hv
        exact ⟨[], List.nodup_nil, rfl, rfl⟩
      · simp only [G₀, hS, ↓reduceIte, noneRow] at hv
        rw [List.getD_eq_getElem _ _ (by simp [t.isLt]), List.getElem_replicate] at hv
        cases hv
    · have hS' : S = ∅ := Finset.card_eq_zero.1 (by omega)
      subst hS'
      exact ⟨dist x.dist 0 t.val, by simp only [G₀, ↓reduceIte, hrow0],
        isLeast_walkCosts_empty _ t⟩
  have hinit : hkInit x = ⟨⟨x.dist, 0⟩, tabulateLSB n fun bs => G₀ (setOfBits n bs)⟩ := by
    rw [hkInit, initTable, hn_eq, Nat.succ_sub_one, (iterate_doubleStep _ _ n).1,
      ← tabulateLSB_eq_single_false]
    refine congrArg (HKState.mk _) (tabulateLSB_congr fun bs hbs => ?_)
    have hiff : setOfBits n bs = ∅ ↔ bs = List.replicate n false := by
      refine ⟨fun h => List.ext_getElem (by simp [hbs]) fun j hj₁ _ => ?_,
        fun h => h ▸ setOfBits_replicate_false n⟩
      rw [List.getElem_replicate]
      have hnot : (⟨j, hj₁.trans_eq hbs⟩ : Fin n) ∉ setOfBits n bs := by rw [h]; simp
      simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and,
        List.getD_eq_getElem _ _ hj₁] at hnot
      exact Bool.eq_false_iff.2 hnot
    simp [G₀, hiff]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨⟨G₀, congrArg HKState.table hinit, hStage0⟩, fun k hk => ?_⟩
    obtain rfl : k = 0 := by omega
    exact ⟨G₀, congrArg HKState.param hinit, congrArg HKState.table hinit, hStage0.1⟩
  · let step1 : ℕ × List Row → ℕ × List Row := fun q =>
      (q.1 + 1, passStep (fun r₀ r₁ =>
        relaxRow (x.dist.getD (q.1 + 1) []) (r₀.getD (q.1 + 1) none) r₁) q.2)
    have hstep1_fst (L : List Row) (i : ℕ) : (step1^[i] (0, L)).1 = i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply']; simpa [step1] using ih
    have hsync : ∀ (r : ℕ) (L : List Row),
        (hkStep^[r * n] (hkInit x)).param = ⟨x.dist, 0⟩ →
        (hkStep^[r * n] (hkInit x)).table = L →
        ∀ i ≤ n,
          (hkStep^[r * n + i] (hkInit x)).param = ⟨x.dist, if i = n then 0 else i⟩ ∧
          (hkStep^[r * n + i] (hkInit x)).table = (step1^[i] (0, L)).2 := by
      intro r L h1 h2 i hi
      induction i with
      | zero => simp [h1, h2]
      | succ i ihi =>
        obtain ⟨hs1, hs2⟩ := ihi (by omega)
        simp only [show i ≠ n by omega, ↓reduceIte] at hs1
        rw [← Nat.add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply' step1,
          hkStep]
        simp only [hs1, hs2, hn_eq, Nat.succ_sub_one]
        refine ⟨by simp, ?_⟩
        dsimp only [step1]
        rw [hstep1_fst L i, passStep]
    have hstage : ∀ r ≤ n, ∃ G_r : Finset (Fin n) → Row,
        (hkStep^[r * n] (hkInit x)).param = ⟨x.dist, 0⟩ ∧
        (hkStep^[r * n] (hkInit x)).table = tabulateLSB n (fun bs => G_r (setOfBits n bs)) ∧
        StageComplete x.dist n r G_r := by
      intro r hr
      induction r with
      | zero =>
        exact ⟨G₀, by rw [Nat.zero_mul]; exact congrArg HKState.param hinit,
          by rw [Nat.zero_mul]; exact congrArg HKState.table hinit, hStage0⟩
      | succ r ih =>
        obtain ⟨G_r, h1, h2, hSr⟩ := ih (by omega)
        obtain ⟨G_end, _, hsnd, hVG, hmono, hdone⟩ := stage_correct hn_pos r G_r hSr n le_rfl
        obtain ⟨hs1, hs2⟩ := hsync r _ h1 h2 n le_rfl
        simp only [↓reduceIte] at hs1
        simp only [Nat.sub_self, List.rotate_zero] at hsnd
        rw [(by ring : (r + 1) * n = r * n + n)]
        exact ⟨G_end, hs1, hs2.trans hsnd,
          stage_complete_succ hn_pos G_r hSr G_end hVG hmono hdone⟩
    refine ⟨?_, fun k hk => ?_⟩
    · obtain ⟨G_end, -, h2, hSn⟩ := hstage n le_rfl
      exact ⟨G_end, h2, hSn⟩
    · let r := k / n
      let i := k % n
      have hdiv_mod : r * n + i = k := by rw [mul_comm]; exact Nat.div_add_mod k n
      have hi_lt : i < n := Nat.mod_lt k hn_pos
      have hr_le : r ≤ n :=
        Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ i).trans (hdiv_mod.symm ▸ hk)) hn_pos
      obtain ⟨G_r, h1, h2, hSr⟩ := hstage r hr_le
      obtain ⟨G, -, hsnd, hVG, -⟩ := stage_correct hn_pos r G_r hSr i hi_lt.le
      obtain ⟨hs1, hs2⟩ := hsync r _ h1 h2 i hi_lt.le
      simp only [hi_lt.ne, ↓reduceIte] at hs1
      rw [hdiv_mod] at hs1 hs2
      exact ⟨G, hs1, hs2.trans hsnd, hVG⟩

private theorem tmOptCost_eq_heldKarp (x : TSPInstance) {n : ℕ} (hn : x.dist.length = n + 1) :
    tmOptCost x = heldKarp (fun i j : Fin (n + 1) => dist x.dist i j) := by
  dsimp only [tmOptCost]
  rw [hn, Nat.succ_sub_one]
  obtain ⟨⟨G, h2, hSn⟩, -⟩ := hkStep_invariant x hn
  rw [h2, foldl_last_tabulateLSB, setOfBits_replicate_true]
  obtain ⟨v, hv, hv_least⟩ := hSn.2 Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]) 0
  rw [Fin.val_zero, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?] at hv
  rw [List.headD_eq_head?_getD, hv, Option.getD_some]
  exact hv_least.unique (isLeast_heldKarp _)

private theorem tmDecide_eq_heldKarpDecide (x : TSPInstance) :
    tmDecide x = heldKarpDecide x := by
  unfold tmDecide heldKarpDecide
  cases h : x.dist.length with
  | zero => rfl
  | succ n =>
    simp only [tmOptCost_eq_heldKarp x h]

private theorem length_dist_le (x : TSPInstance) : x.dist.length ≤ (encTSP x).length :=
  (length_le_length_encList _ _).trans (encTSP_dist_length_le x)

private theorem computableInO_weaken_symm {α β : Type*} {f : α → β} {encIn : α ↪ List Bool}
    {encOut : β ↪ List Bool} {T T' : α → ℕ}
    (h : ComputableInOWithOutput f encIn encOut T T) (hT : T ≼ T') :
    ComputableInOWithOutput f encIn encOut T' T' :=
  h.weaken hT hT

/-- Exponential-polynomial resource bound `2 ^ (n - 1) * (|encTSP x| + 1) ^ e`. -/
private abbrev expPoly (e : ℕ) (x : TSPInstance) : ℕ :=
  2 ^ (x.dist.length - 1) * ((encTSP x).length + 1) ^ e

private theorem expPoly_pos (e : ℕ) (x : TSPInstance) : 1 ≤ expPoly e x :=
  Nat.mul_le_mul Nat.one_le_two_pow (Nat.one_le_pow _ _ (Nat.succ_pos _))

/-- The bounds `expPoly a` grow with the exponent `a`. -/
private theorem bigO_expPoly_mono {a b : ℕ} (h : a ≤ b) : expPoly a ≼ expPoly b :=
  .of_le fun _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)

/-- A polynomial `(|x| + 1) ^ a` is within `expPoly b` for `a ≤ b`. -/
private theorem bigO_pow_expPoly {a b : ℕ} (h : a ≤ b) :
    (fun x : TSPInstance => ((encTSP x).length + 1) ^ a) ≼ expPoly b :=
  (BigOLe.of_le fun _ => Nat.le_mul_of_pos_left _ Nat.one_le_two_pow).trans (bigO_expPoly_mono h)

/-- The input length `|x|` is within `expPoly e` for `1 ≤ e`. -/
private theorem bigO_length_expPoly {e : ℕ} (he : 1 ≤ e) :
    (fun x : TSPInstance => (encTSP x).length) ≼ expPoly e :=
  (BigOLe.of_le fun _ => by simp).trans (bigO_pow_expPoly he)

/-- Multiplying an `expPoly b` bound by a factor at most `(|x| + 1) ^ a` stays in `expPoly e`
whenever `a + b ≤ e`. -/
private theorem bigO_mul_expPoly {f g : TSPInstance → ℕ} {a b e : ℕ}
    (hf : ∀ x, f x ≤ ((encTSP x).length + 1) ^ a) (hg : g ≼ expPoly b) (h : a + b ≤ e) :
    (fun x => f x * g x) ≼ expPoly e :=
  (BigOLe.mul_left f hg (expPoly_pos b)).trans_le fun x =>
    (Nat.mul_le_mul_right _ (hf x)).trans (by
      simp only [expPoly]
      rw [← mul_assoc, mul_comm (((encTSP x).length + 1) ^ a), mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) h))

/-- A product `p x * (f x) ^ d` with `p x ≤ kp * 2 ^ (n - 1)` and `f x ≤ kf * (|x| + 1) ^ a`
is within `expPoly e` whenever `a * d ≤ e`. -/
private theorem bigO_mul_pow_expPoly_of_le {p f : TSPInstance → ℕ} {kp kf a d e : ℕ}
    (hp : ∀ x, p x ≤ kp * 2 ^ (x.dist.length - 1))
    (hf : ∀ x, f x ≤ kf * ((encTSP x).length + 1) ^ a) (h : a * d ≤ e) :
    (fun x => p x * (f x) ^ d) ≼ expPoly e :=
  ⟨kp * kf ^ d, fun x => by
    calc p x * (f x) ^ d
        ≤ kp * 2 ^ (x.dist.length - 1) * (kf * ((encTSP x).length + 1) ^ a) ^ d :=
          Nat.mul_le_mul (hp x) (Nat.pow_le_pow_left (hf x) d)
      _ = kp * kf ^ d * (2 ^ (x.dist.length - 1) * ((encTSP x).length + 1) ^ (a * d)) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ kp * kf ^ d * (expPoly e x + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ_of_le
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)))⟩

/-- A power `(f x) ^ d` with `f x ≤ k * (|x| + 1) ^ a` is within `expPoly e` for `a * d ≤ e`. -/
private theorem bigO_pow_expPoly_of_le {f : TSPInstance → ℕ} {k a d e : ℕ}
    (hf : ∀ x, f x ≤ k * ((encTSP x).length + 1) ^ a) (h : a * d ≤ e) :
    (fun x => (f x) ^ d) ≼ expPoly e := by
  simpa only [one_mul] using bigO_mul_pow_expPoly_of_le (p := fun _ => 1) (kp := 1)
    (fun _ => by simpa using Nat.one_le_two_pow) hf h

private theorem mod_le_encTSP_length {x : TSPInstance} {n k : ℕ} (hx : x.dist.length = n + 1)
    (hk : k ≤ n * n) : k % n ≤ (encTSP x).length := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [Nat.eq_zero_of_le_zero hk]
  · have hn_le : n + 1 ≤ (encTSP x).length := hx ▸ length_dist_le x
    have := Nat.mod_lt k hn_pos
    omega

/-- Uniform size bounds on an intermediate state of the Held–Karp Turing-machine loop. -/
private structure HKIterBound (x : TSPInstance) (st : HKState) : Prop where
  tableLen : st.table.length ≤ 2 ^ (x.dist.length - 1)
  rowLen : ∀ r ∈ st.table, (encRow r).length ≤ 4 * ((encTSP x).length + 1) ^ 2
  distLen : (encList (encList encNat) st.param.dist).length ≤ (encTSP x).length
  idxLen : (encUnary st.param.vertex).length ≤ (encTSP x).length
  stateLen : (encHKState st).length ≤ 16 * expPoly 2 x

private theorem hkIterBound (x : TSPInstance) {k : ℕ}
    (hk : k ≤ (x.dist.length - 1) * (x.dist.length - 1)) :
    HKIterBound x (hkStep^[k] (hkInit x)) := by
  cases hx : x.dist.length with
  | zero =>
    rw [hx] at hk
    obtain rfl : k = 0 := by omega
    have hxnil : x.dist = [] := List.length_eq_zero_iff.1 hx
    have hst0 : hkInit x = ⟨⟨[], 0⟩, [[]]⟩ := by simp [hkInit, initTable, hxnil, row0]
    rw [Function.iterate_zero_apply, hst0]
    refine ⟨by simp [hx], fun r hr => by simp [List.mem_singleton.1 hr, encRow], by simp,
      by simp [encUnary_apply], ?_⟩
    have hlen_st : (encHKState ⟨⟨[], 0⟩, ([[]] : List Row)⟩).length ≤ 12 := by
      simp [encHKState_apply, encHKStateFields, encHKParam_apply, encHKParamFields, encProd_apply,
        encList_cons, encList_nil, encUnary_apply, Cslib.Encoding.delimit, encRow]
    have := expPoly_pos 2 x
    omega
  | succ n =>
    rw [hx, Nat.add_sub_cancel] at hk
    set st := hkStep^[k] (hkInit x)
    obtain ⟨-, hstep_inv⟩ := hkStep_invariant x hx
    obtain ⟨G, h1, h2, hVG⟩ := hstep_inv k hk
    have hlen_st2 : st.table.length = 2 ^ n := by rw [h2, length_tabulateLSB]
    have hmem_row : ∀ r ∈ st.table, ∃ S : Finset (Fin n), r = G S := by
      have htab : ∀ (m : ℕ) (f : List Bool → Row) (a : Row),
          a ∈ tabulateLSB m f → ∃ bs, a = f bs := fun m => by
        induction m with
        | zero => exact fun f a ha => ⟨[], List.mem_singleton.1 ha⟩
        | succ m ih =>
          intro f a ha
          rcases mem_interleave.1 ha with h | h <;> obtain ⟨bs, hbs⟩ := ih _ _ h
          exacts [⟨false :: bs, hbs⟩, ⟨true :: bs, hbs⟩]
      intro r hr
      obtain ⟨bs, rfl⟩ := htab n _ r (h2 ▸ hr)
      exact ⟨_, rfl⟩
    have hrow_len : ∀ r ∈ st.table, (encRow r).length ≤ 4 * ((encTSP x).length + 1) ^ 2 := by
      intro r hr
      obtain ⟨S, rfl⟩ := hmem_row r hr
      obtain ⟨hGS_len, hGS_val⟩ := hVG S
      have hn_le_L : n + 1 ≤ (encTSP x).length := hx ▸ length_dist_le x
      have hmax_lt : maxDist x.dist < 2 ^ (encTSP x).length := maxDist_lt_two_pow x
      have hL_lt : n + 1 < 2 ^ (encTSP x).length := hn_le_L.trans_lt Nat.lt_two_pow_self
      have hopt_le : ∀ o ∈ G S, (encSilentOption encNat o).length ≤ 2 * (encTSP x).length + 1 := by
        intro o ho
        cases o with
        | none => simp
        | some v =>
          obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.1 ho
          have hv : (G S).getD j none = some v := by rw [List.getD_eq_getElem _ _ hj, hj_eq]
          obtain ⟨L, hLnd, hLset, rfl⟩ := hGS_val ⟨j, hGS_len ▸ hj⟩ v hv
          have hL_len : L.length ≤ n := by
            rw [← List.toFinset_card_of_nodup hLnd, hLset]
            exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
          have hwc := walkCost_le_mul_maxDist x.dist (0 : Fin (n + 1)) (L.map Fin.succ)
            ⟨j, hGS_len ▸ hj⟩
          simp only [List.length_map] at hwc
          have hlt2 : walkCost (fun a b : Fin (n + 1) => dist x.dist a b) 0 (L.map Fin.succ)
              ⟨j, hGS_len ▸ hj⟩ < 2 ^ (2 * (encTSP x).length) := by
            calc _ ≤ (L.length + 1) * maxDist x.dist := hwc
              _ ≤ (n + 1) * maxDist x.dist := Nat.mul_le_mul_right _ (by omega)
              _ < 2 ^ (encTSP x).length * 2 ^ (encTSP x).length :=
                Nat.mul_lt_mul_of_lt_of_lt hL_lt hmax_lt
              _ = 2 ^ (2 * (encTSP x).length) := by rw [← pow_add, two_mul]
          have hnat := length_encNat_le_of_lt_two_pow hlt2
          enc_len
      calc (encRow (G S)).length
          ≤ (G S).length * (2 * (2 * (encTSP x).length + 1) + 1) :=
            length_encList_le (encSilentOption encNat) (G S) hopt_le
        _ = (n + 1) * (4 * (encTSP x).length + 3) := by rw [hGS_len]; ring
        _ ≤ (encTSP x).length * (4 * (encTSP x).length + 3) := Nat.mul_le_mul_right _ hn_le_L
        _ ≤ 4 * ((encTSP x).length + 1) ^ 2 := by nlinarith only
    have htab_len : (encList encRow st.table).length ≤
        2 ^ n * (8 * ((encTSP x).length + 1) ^ 2 + 2) + 1 := by
      have hsum := hlen_st2 ▸ length_encList_le encRow st.table hrow_len
      exact hsum.trans (by nlinarith only [Nat.one_le_two_pow (n := n)])
    have hdist_le := encTSP_dist_length_le x
    have hmod_le := mod_le_encTSP_length hx hk
    refine ⟨by rw [hx, Nat.add_sub_cancel]; exact hlen_st2.le, hrow_len,
      by rw [h1]; exact hdist_le,
      by enc_len [st, h1], ?_⟩
    have hst_len : (encHKState st).length ≤
        2 ^ n * (8 * ((encTSP x).length + 1) ^ 2 + 2) + 6 * ((encTSP x).length + 1) := by
      enc_len [encHKState_apply, encHKStateFields, encHKParam_apply, encHKParamFields, st, h1]
        at htab_len ⊢
    simp only [expPoly, hx, Nat.add_sub_cancel]
    have hL := Nat.le_self_pow two_ne_zero ((encTSP x).length + 1)
    nlinarith only [hst_len, hL, Nat.one_le_pow 2 ((encTSP x).length + 1) (Nat.succ_pos _),
      @Nat.one_le_two_pow n]

private theorem computableInPolyTime_citiesSubOne :
    ComputableInPolyTime (fun x : TSPInstance => x.dist.length - 1) encTSP encNat := by
  polytime

private theorem computableInO_hkInit :
    ∃ d, ComputableInOWithOutput hkInit encTSP encHKState (expPoly d) (expPoly d) := by
  have hdist : ComputableInPolyTime TSPInstance.dist encTSP (encList (encList encNat)) := by
    fun_prop
  have hrow0 : ComputableInPolyTime (fun x : TSPInstance => [row0 x.dist])
      encTSP (encList encRow) := by
    polytime [row0, dist, encRow]
  have hnone : ComputableInPolyTime (fun x : TSPInstance => [noneRow x.dist.length])
      encTSP (encList encRow) := by
    polytime [noneRow, encRow]
  obtain ⟨di, hi⟩ := (hrow0.prod hnone).exists_computableInO_pow
  obtain ⟨dn, hn⟩ := computableInPolyTime_citiesSubOne.exists_computableInO_pow
  obtain ⟨dd, hd_inO⟩ := hdist.exists_computableInO_pow
  have hstep : ComputableInOWithOutput doubleStep
      (encProd (encList encRow) (encList encRow)) (encProd (encList encRow) (encList encRow))
      (fun p => (encProd (encList encRow) (encList encRow) p).length)
      (fun p => (encProd (encList encRow) (encList encRow) p).length) :=
    computableInO_weaken_symm
      (by
        unfold doubleStep
        fun_prop)
      ⟨4, fun p => by enc_len⟩
  let B : TSPInstance → ℕ := fun x => 64 * expPoly 2 x
  have hB : ∀ x k, k ≤ x.dist.length - 1 →
      (encProd (encList encRow) (encList encRow)
        (doubleStep^[k] ([row0 x.dist], [noneRow x.dist.length]))).length ≤ B x := by
    intro x k hk
    have hrow0_len : (encRow (row0 x.dist)).length ≤ 3 * ((encTSP x).length + 1) ^ 2 := by
      have hopt : ∀ o ∈ row0 x.dist, (encSilentOption encNat o).length ≤ (encTSP x).length + 1 := by
        intro o ho
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 ho
        have hnat := length_encNat_le_of_lt_two_pow
          ((dist_le_maxDist x.dist 0 t).trans_lt (maxDist_lt_two_pow x))
        enc_len
      have h1 := length_encList_le (encSilentOption encNat) (row0 x.dist) hopt
      simp only [row0, List.length_map, List.length_range] at h1
      change (encRow (row0 x.dist)).length ≤ _ at h1
      nlinarith only [h1, length_dist_le x]
    have hnone_len : (encRow (noneRow x.dist.length)).length ≤ (encTSP x).length := by
      simpa [encRow, noneRow, length_encList, encSilentOption_none] using length_dist_le x
    have hsum_rep (m : ℕ) (r : Row) :
        (encList encRow (List.replicate m r)).length = m * (2 * (encRow r).length + 1) := by
      rw [length_encList, List.map_replicate, List.sum_replicate, smul_eq_mul]
    rw [length_encProd, (iterate_doubleStep _ _ k).1, (iterate_doubleStep _ _ k).2,
      List.singleton_append, encList_cons, List.length_append, length_delimit, hsum_rep, hsum_rep]
    have hpow : 2 ^ k ≤ 2 ^ (x.dist.length - 1) := Nat.pow_le_pow_right (by decide) hk
    have hnr : 2 * (encRow (noneRow x.dist.length)).length + 1 ≤
        6 * ((encTSP x).length + 1) ^ 2 + 1 := by
      have := Nat.le_self_pow two_ne_zero ((encTSP x).length + 1)
      omega
    simp only [B, expPoly]
    nlinarith only [hrow0_len, Nat.mul_le_mul ((Nat.sub_le _ 1).trans hpow) hnr,
      Nat.mul_le_mul hpow hnr, @Nat.one_le_two_pow (x.dist.length - 1),
      Nat.one_le_pow 2 ((encTSP x).length + 1) (Nat.succ_pos _)]
  have hit := ComputableInOWithOutput.iterate hn hi hstep (R := B) (Q := B) (B := B) hB hB hB
  have hinit_all : ComputableInOWithOutput hkInit encTSP encHKState _ _ :=
    encHKState_mk_inO (encHKParam_mk_inO hd_inO (ComputableInOWithOutput.const 0))
      ((ComputableInOWithOutput.fst _ _).comp_linear hit)
  let e := max (max dd di) (max dn 2)
  have hdd := bigO_pow_expPoly (a := dd) (b := e + 1) (by omega)
  have hdi := bigO_pow_expPoly (a := di) (b := e + 1) (by omega)
  have hdn := bigO_pow_expPoly (a := dn) (b := e + 1) (by omega)
  have hlen := bigO_length_expPoly (e := e + 1) (by omega)
  have h2 := bigO_expPoly_mono (a := 2) (b := e) (by omega)
  have hMN := bigO_expPoly_mono (a := e) (b := e + 1) (by omega)
  have hcnt_le (x : TSPInstance) : (encNat (x.dist.length - 1)).length ≤ (encTSP x).length :=
    (length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self).trans
      ((Nat.sub_le _ 1).trans (length_dist_le x))
  have hcnt_len : (fun x => (encNat (x.dist.length - 1)).length) ≼ expPoly (e + 1) :=
    (BigOLe.of_le hcnt_le).trans hlen
  have hcnt_sq : (fun x => ((encNat (x.dist.length - 1)).length + 1) ^ 2) ≼ expPoly e :=
    bigO_pow_expPoly_of_le (k := 1) (a := 1) (d := 2)
      (fun x => by simpa only [one_mul, pow_one] using Nat.add_le_add_right (hcnt_le x) 1)
      (by omega)
  have hprod : (fun x => (x.dist.length - 1 + 1) *
      (B x + B x + ((encNat (x.dist.length - 1)).length + 1) ^ 2)) ≼ expPoly (e + 1) :=
    bigO_mul_expPoly (a := 1) (b := e)
      (fun x => by
        simpa only [pow_one] using
          Nat.add_le_add_right ((Nat.sub_le _ 1).trans (length_dist_le x)) 1)
      (by bigO) (by omega)
  exact ⟨e + 1, hinit_all.weaken (by bigO) (by bigO)⟩

private theorem computableInO_hkStep :
    ∃ d, ComputableInOWithOutput hkStep encHKState encHKState
      (fun st => (encHKState st).length +
        (st.table.length + 1) * ((encList (encList encNat) st.param.dist).length +
          (encUnary st.param.vertex).length +
          listMax (fun r => (encRow r).length) st.table + 1) ^ d)
      (fun st => (encHKState st).length +
        (st.table.length + 1) * ((encList (encList encNat) st.param.dist).length +
          (encUnary st.param.vertex).length +
          listMax (fun r => (encRow r).length) st.table + 1) ^ d) := by
  obtain ⟨de, hev₀⟩ := ComputableInOWithOutput.streamEvens encRow
  have hev := hev₀.mono_le (fun _ => le_rfl)
    (fun L => Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos L.length)) _)
  obtain ⟨do_, hodds⟩ := computableInO_passOdds
  have hnextParam : ComputableInPolyTime
      (fun p : HKParam => ⟨p.dist, if p.vertex + 1 = p.dist.length - 1 then 0 else p.vertex + 1⟩)
      encHKParam encHKParam :=
    encHKParam_mk_polyTime (by fun_prop)
      (((ComputableInDegree.eq encUnary).computableInPolyTime.comp
        (by fun_prop : ComputableInPolyTime (fun p : HKParam => (p.vertex + 1, p.dist.length - 1))
          encHKParam (encProd encUnary encUnary))).ite_decide (const 0) (by fun_prop))
  have hrowParam : ComputableInPolyTime
      (fun p : HKParam => (⟨p.dist.getD (p.vertex + 1) [], p.vertex⟩ : OddParams))
      encHKParam encOddParams :=
    encOddParams_mk_polyTime (listGetDWithInput (by fun_prop) (by fun_prop) []) (by fun_prop)
  obtain ⟨d₁, hP₁⟩ := hnextParam.exists_computableInO_pow
  obtain ⟨d₂, hP₂⟩ := hrowParam.exists_computableInO_pow
  have hfull := encHKState_mk_inO (hP₁.comp encHKState_param_inO)
    (ComputableInOWithOutput.listAppend' (hev.comp encHKState_table_inO)
      (hodds.comp ((hP₂.comp encHKState_param_inO).prod encHKState_table_inO)))
  let d := max (max d₁ d₂) (max de do_) + 1
  let M : HKState → ℕ := fun st =>
    (encList (encList encNat) st.param.dist).length + (encUnary st.param.vertex).length +
      listMax (fun r => (encRow r).length) st.table + 1
  let Q : HKState → ℕ := fun st => (encHKState st).length + (st.table.length + 1) * M st ^ d
  have hE : (fun st : HKState => (encHKState st).length) ≼ Q := .of_le fun _ => Nat.le_add_right _ _
  have hL : (fun st : HKState => (encList encRow st.table).length) ≼ Q :=
    (BigOLe.of_le fun st => encHKState_table_length_le st).trans hE
  have hpow {a : HKState → ℕ} {e : ℕ} (he : e ≤ d) (ha : ∀ st, a st ≤ 4 * M st) :
      (fun st => (st.table.length + 1) * (a st) ^ e) ≼ Q :=
    ⟨4 ^ d, fun st => by
      have h1 : (a st) ^ e ≤ 4 ^ d * M st ^ d :=
        (Nat.pow_le_pow_left (ha st) e).trans
          ((Nat.pow_le_pow_right (by simp only [M]; omega) he).trans_eq (mul_pow _ _ _))
      exact (Nat.mul_le_mul_left _ h1).trans (by
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left _ (Nat.le_succ_of_le (Nat.le_add_left _ _)))⟩
  have hpow' {a : HKState → ℕ} {e : ℕ} (he : e ≤ d) (ha : ∀ st, a st ≤ 4 * M st) :
      (fun st => (a st) ^ e) ≼ Q :=
    (BigOLe.of_le fun st => Nat.le_mul_of_pos_left _ (Nat.succ_pos st.table.length)).trans
      (hpow he ha)
  have hodd_le (st : HKState) :
      (encOddParams ⟨st.param.dist.getD (st.param.vertex + 1) [], st.param.vertex⟩).length ≤
        3 * M st := by
    have hg : (encList encNat (st.param.dist.getD (st.param.vertex + 1) [])).length ≤
        (encList (encList encNat) st.param.dist).length + 1 := by
      rw [List.getD_eq_getElem?_getD]
      cases hget : st.param.dist[st.param.vertex + 1]? with
      | none => simp
      | some row =>
        exact (length_le_encList_of_mem (encList encNat) (List.mem_of_getElem? hget)).trans
          (Nat.le_succ _)
    enc_len [encOddParams_apply, encOddParamsFields, M]
  have hpar (e : ℕ) (he : e ≤ d) :
      (fun st : HKState => ((encHKParam st.param).length + 1) ^ e) ≼ Q :=
    hpow' he fun st => by enc_len [encHKParam_apply, encHKParamFields, M]
  have h1 := hpar d₁ (by omega)
  have h2 := hpar d₂ (by omega)
  have hev' : (fun st : HKState =>
      (st.table.length + 1) * (listMax (fun r => (encRow r).length) st.table + 1) ^ de) ≼ Q :=
    hpow (by omega) fun st => by simp only [M]; omega
  have hodd_pair : (fun st : HKState =>
      (encProd encOddParams (encList encRow)
        (⟨st.param.dist.getD (st.param.vertex + 1) [], st.param.vertex⟩, st.table)).length) ≼
      Q := by
    have hodd : (fun st : HKState =>
        (encOddParams ⟨st.param.dist.getD (st.param.vertex + 1) [], st.param.vertex⟩).length) ≼
          Q :=
      (BigOLe.of_le fun st => (pow_one (3 * M st)).symm ▸ hodd_le st).trans
        (hpow' (a := fun st => 3 * M st) (e := 1) (by omega) fun _ => by omega)
    exact (BigOLe.of_le fun st => by rw [length_encProd]).trans (by bigO)
  have hodds' : (fun st : HKState => (st.table.length + 1) *
      ((encOddParams ⟨st.param.dist.getD (st.param.vertex + 1) [], st.param.vertex⟩).length +
        listMax (fun r => (encRow r).length) st.table + 1) ^ do_) ≼ Q :=
    hpow (by omega) fun st => by have := hodd_le st; simp only [M] at this ⊢; omega
  exact ⟨d, computableInO_weaken_symm hfull (by dsimp only [Function.comp_def]; bigO)⟩

private theorem computableInO_tmOptCost :
    ∃ e, ComputableInOWithOutput tmOptCost encTSP encNat (expPoly e) (expPoly e) := by
  obtain ⟨dc, hcnt⟩ :=
    (binary_mul' computableInPolyTime_citiesSubOne
      computableInPolyTime_citiesSubOne).exists_computableInO_pow
  obtain ⟨d₀, hinit⟩ := computableInO_hkInit
  obtain ⟨ds, hstep⟩ := computableInO_hkStep
  obtain ⟨dl, hlastHead⟩ := computableInO_lastRowHead
  let B : TSPInstance → ℕ := fun x => 16 * expPoly 2 x
  let R : TSPInstance → ℕ := fun x => B x + 2 * 8 ^ ds * expPoly (2 * ds) x
  have hstep_cost (x : TSPInstance) (k : ℕ) (hk : k ≤ (x.dist.length - 1) * (x.dist.length - 1)) :
      let st := hkStep^[k] (hkInit x)
      (encHKState st).length + (st.table.length + 1) *
        ((encList (encList encNat) st.param.dist).length + (encUnary st.param.vertex).length +
          listMax (fun r => (encRow r).length) st.table + 1) ^ ds ≤ R x := by
    have hb := hkIterBound x hk
    have hlen := hb.tableLen
    have hdist := hb.distLen
    have hidx := hb.idxLen
    have hmax := listMax_le hb.rowLen
    have hL := Nat.le_self_pow two_ne_zero ((encTSP x).length + 1)
    have hpow1 : 1 ≤ 2 ^ (x.dist.length - 1) := Nat.one_le_two_pow
    refine Nat.add_le_add hb.stateLen
      ((Nat.mul_le_mul (by omega : _ ≤ 2 * 2 ^ (x.dist.length - 1))
        (Nat.pow_le_pow_left (by omega : _ ≤ 8 * ((encTSP x).length + 1) ^ 2) ds)).trans_eq ?_)
    simp only [expPoly, Nat.mul_pow, ← pow_mul]
    ring
  have hit := ComputableInOWithOutput.iterate hcnt hinit hstep (R := R) (Q := R) (B := B)
    hstep_cost hstep_cost fun x k hk => (hkIterBound x hk).stateLen
  have hval := hlastHead.comp (encHKState_table_inO.comp hit)
  let e := max (max dc d₀) (max (2 * ds) (max (2 * dl) 4))
  have hcnt_le (x : TSPInstance) :
      (x.dist.length - 1) * (x.dist.length - 1) + 1 ≤ ((encTSP x).length + 1) ^ 2 := by
    have : x.dist.length - 1 ≤ (encTSP x).length := (Nat.sub_le _ _).trans (length_dist_le x)
    nlinarith only [this]
  have hcnt_nat (x : TSPInstance) :
      (encNat ((x.dist.length - 1) * (x.dist.length - 1))).length ≤ ((encTSP x).length + 1) ^ 2 :=
    (length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self).trans
      ((Nat.le_succ _).trans (hcnt_le x))
  have hdc := bigO_pow_expPoly (a := dc) (b := e) (by omega)
  have hinitM := bigO_expPoly_mono (a := d₀) (b := e) (by omega)
  have h2 := bigO_expPoly_mono (a := 2) (b := e) (by omega)
  have hds := bigO_expPoly_mono (a := 2 * ds) (b := e) (by omega)
  have hMN := bigO_expPoly_mono (a := e) (b := e + 2) (by omega)
  have hcnt_len : (fun x => (encNat ((x.dist.length - 1) * (x.dist.length - 1))).length) ≼
      expPoly e := (BigOLe.of_le hcnt_nat).trans (bigO_pow_expPoly (by omega))
  have hcnt_sq : (fun x => ((encNat ((x.dist.length - 1) * (x.dist.length - 1))).length + 1) ^ 2) ≼
      expPoly e :=
    bigO_pow_expPoly_of_le (k := 2) (a := 2) (d := 2)
      (fun x => by
        have := hcnt_nat x
        have := Nat.one_le_pow 2 ((encTSP x).length + 1) (Nat.succ_pos _)
        omega) (by omega)
  let fin (x : TSPInstance) : HKState :=
    hkStep^[(x.dist.length - 1) * (x.dist.length - 1)] (hkInit x)
  have hst : (fun x => (encHKState (fin x)).length) ≼ expPoly e :=
    (BigOLe.of_le fun x => (hkIterBound x le_rfl).stateLen).trans (by bigO)
  have htab : (fun x => (encList encRow (fin x).table).length) ≼ expPoly e :=
    (BigOLe.of_le fun x => encHKState_table_length_le (fin x)).trans hst
  have hrows : (fun x => ((fin x).table.length + 1) *
      (listMax (fun r => (encRow r).length) (fin x).table + 1) ^ dl) ≼ expPoly e :=
    bigO_mul_pow_expPoly_of_le (kp := 2) (kf := 5) (a := 2)
      (fun x => by
        have := (hkIterBound x le_rfl).tableLen
        have := @Nat.one_le_two_pow (x.dist.length - 1)
        dsimp only [fin]
        omega)
      (fun x => by
        have := listMax_le (hkIterBound x le_rfl).rowLen
        have := Nat.one_le_pow 2 ((encTSP x).length + 1) (Nat.succ_pos _)
        dsimp only [fin]
        omega) (by omega)
  have hmaxPow : (fun x => (listMax (fun r => (encRow r).length) (fin x).table + 1) ^ dl) ≼
      expPoly e := (BigOLe.of_le fun x => Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hrows
  have hprod : (fun x => ((x.dist.length - 1) * (x.dist.length - 1) + 1) *
      (R x + B x + ((encNat ((x.dist.length - 1) * (x.dist.length - 1))).length + 1) ^ 2)) ≼
        expPoly (e + 2) :=
    bigO_mul_expPoly (b := e) hcnt_le (by bigO) (by omega)
  refine ⟨e + 2, hval.weaken ?_ ?_⟩
  · dsimp only [Function.comp_def]
    bigO
  · dsimp only [Function.comp_def]
    bigO

private theorem length_encNat_tmOptCost_le (x : TSPInstance) :
    (encNat (tmOptCost x)).length ≤ 4 * ((encTSP x).length + 1) ^ 2 + 2 := by
  dsimp only [tmOptCost]
  set fin := (hkStep^[(x.dist.length - 1) * (x.dist.length - 1)] (hkInit x)).table
  have hlast_max : (encRow (fin.foldl (fun _ r => r) [])).length ≤
      4 * ((encTSP x).length + 1) ^ 2 := by
    have h1 := length_encRow_foldl_last_le fin []
    simp only [encRow, encList_nil, List.length_nil, Nat.zero_max] at h1
    exact h1.trans (listMax_le (hkIterBound x le_rfl).rowLen)
  rcases hlast : fin.foldl (fun _ r => r) [] with _ | ⟨_ | v, rest⟩
  · simp [encNat_apply]
  · simp [encNat_apply]
  · rw [hlast] at hlast_max
    enc_len [encRow, List.headD_cons, Option.getD_some] at hlast_max ⊢

private theorem computableInO_tmDecide :
    ∃ e, ComputableInOWithOutput tmDecide encTSP encBool (expPoly e) (expPoly e) := by
  have hzero_poly : ComputableInPolyTime (fun x : TSPInstance => decide (x.dist.length = 0))
      encTSP encBool :=
    ComputableInDegree.unary_isZero.computableInPolyTime.comp
      ((length_list _).comp (by fun_prop :
        ComputableInPolyTime TSPInstance.dist encTSP (encList (encList encNat))))
  obtain ⟨dz, hzero⟩ := hzero_poly.exists_computableInO_pow
  obtain ⟨e₀, hopt⟩ := computableInO_tmOptCost
  obtain ⟨db, hbound⟩ :=
    (by fun_prop : ComputableInPolyTime TSPInstance.bound encTSP encNat).exists_computableInO_pow
  obtain ⟨dle, hle⟩ := ComputableInPolyTime.binary_le.exists_computableInO_pow
  have hif :=
    (hzero.ite (ComputableInOWithOutput.const true) (hle.comp (hopt.prod hbound))).of_enc_eq
    (g := tmDecide) (encC := encBool) fun x => by cases hx : x.dist.length <;> simp [tmDecide, hx]
  let e := max (max dz db) (max e₀ (2 * dle)) + 1
  have hz := bigO_pow_expPoly (a := dz) (b := e) (by omega)
  have hb := bigO_pow_expPoly (a := db) (b := e) (by omega)
  have ho := bigO_expPoly_mono (a := e₀) (b := e) (by omega)
  have hL := bigO_length_expPoly (e := e) (by omega)
  have hcmp : (fun x => ((encProd encNat encNat (tmOptCost x, x.bound)).length + 1) ^ dle) ≼
      expPoly e :=
    bigO_pow_expPoly_of_le (k := 15) (a := 2) (d := dle)
      (fun x => by
        have h1 := length_encNat_tmOptCost_le x
        have h2 := encTSP_bound_length_le x
        have h3 := Nat.le_self_pow two_ne_zero ((encTSP x).length + 1)
        have h4 := Nat.one_le_pow 2 ((encTSP x).length + 1) (Nat.succ_pos _)
        enc_len) (by omega)
  exact ⟨e, computableInO_weaken_symm hif (by bigO)⟩

end TuringRealization

/-- **`TSP` in exponential time `2 ^ (n - 1) · poly(|encTSP x|)` on multi-tape Turing machines.**
`heldKarpDecide` is computable within time and space
`O(2 ^ (x.dist.length - 1) · (|encTSP x| + 1) ^ e)` for some polynomial exponent `e`. -/
theorem exists_computableInO_heldKarpDecide :
    ∃ e : ℕ,
      Turing.MultiTapeTM.ComputableInOWithOutput heldKarpDecide encTSP Turing.MultiTapeTM.encBool
      (fun x => 2 ^ (x.dist.length - 1) * ((encTSP x).length + 1) ^ e)
      (fun x => 2 ^ (x.dist.length - 1) * ((encTSP x).length + 1) ^ e) := by
  obtain ⟨e, h⟩ := computableInO_tmDecide
  exact ⟨e, h.of_enc_eq fun x =>
    congrArg Turing.MultiTapeTM.encBool (tmDecide_eq_heldKarpDecide x).symm⟩

/-- **`TSP` is in `DTIME(2 ^ (n - 1) · poly(|encTSP x|))`** on multi-tape Turing machines, where
`n = x.dist.length` is the number of cities (`μ x = x.dist.length - 1`, `δ = 1`). -/
theorem decidableInExpTime :
    DecidableInExpTime TSP encTSP (fun x => x.dist.length - 1) 1 := by
  obtain ⟨e, ⟨c, hc, hT⟩⟩ := exists_computableInO_heldKarpDecide
  refine DecidableInExpTime.of_computableInO ⟨c, hc, hT⟩
    (fun x => (heldKarpDecide_eq_true_iff x).symm) 1 e fun x => ?_
  simp [Real.rpow_natCast]

end Cslib.Complexity.TSP

namespace Cslib.Complexity.HamCycle

open Turing.MultiTapeTM

/-- Deciding `HamCycle` by reducing to `TSP` via `HamCycle.toTSP` and running
`TSP.heldKarpDecide`. -/
theorem heldKarpDecide_toTSP_eq_true_iff (G : Graph) :
    TSP.heldKarpDecide (toTSP G) = true ↔ G ∈ HamCycle :=
  (TSP.heldKarpDecide_eq_true_iff (toTSP G)).trans (toTSP_mem_iff G)

/-- **`HamCycle` in exponential time `2 ^ (n - 1) · poly(|encGraph G|)` on multi-tape Turing
machines**, where `n = G.distinctVertices.length`. -/
theorem exists_computableInO_heldKarpDecide_toTSP :
    ∃ e : ℕ, ComputableInOWithOutput (fun G => TSP.heldKarpDecide (toTSP G)) encGraph encBool
      (fun G => 2 ^ (G.distinctVertices.length - 1) * ((encGraph G).length + 1) ^ e)
      (fun G => 2 ^ (G.distinctVertices.length - 1) * ((encGraph G).length + 1) ^ e) := by
  obtain ⟨e₀, hHK⟩ := TSP.exists_computableInO_heldKarpDecide
  obtain ⟨d, e₁, hdeg⟩ := computableInPolyTime_toTSP.exists_degree
  obtain ⟨c, hlen⟩ := hdeg.2
  refine ⟨d + e₁ * e₀, TSP.computableInO_weaken_symm (hHK.comp hdeg.inO)
    ⟨(c + 1) ^ e₀ + 1, fun G => ?_⟩⟩
  set L := (encGraph G).length + 1
  have hL : 1 ≤ L := Nat.succ_pos _
  have hpow2 : 2 ^ ((toTSP G).dist.length - 1) ≤ 2 ^ (G.distinctVertices.length - 1) :=
    Nat.pow_le_pow_right (by decide) (by unfold toTSP; split_ifs <;> simp)
  have hM : (encTSP (toTSP G)).length + 1 ≤ (c + 1) * L ^ e₁ := by
    have h1 : (encTSP (toTSP G)).length ≤ c * L ^ e₁ := hlen G
    have h2 := Nat.one_le_pow e₁ L hL
    nlinarith
  set M := 2 ^ (G.distinctVertices.length - 1) * L ^ (d + e₁ * e₀)
  have hexp : 2 ^ ((toTSP G).dist.length - 1) * ((encTSP (toTSP G)).length + 1) ^ e₀ ≤
      (c + 1) ^ e₀ * M := by
    calc _ ≤ 2 ^ (G.distinctVertices.length - 1) * ((c + 1) * L ^ e₁) ^ e₀ :=
          Nat.mul_le_mul hpow2 (Nat.pow_le_pow_left hM e₀)
      _ = (c + 1) ^ e₀ * (2 ^ (G.distinctVertices.length - 1) * L ^ (e₁ * e₀)) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hL (Nat.le_add_left _ _)))
  have hd : L ^ d ≤ M :=
    (Nat.pow_le_pow_right hL (Nat.le_add_right _ _)).trans
      (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)
  calc L ^ d + 2 ^ ((toTSP G).dist.length - 1) * ((encTSP (toTSP G)).length + 1) ^ e₀
      ≤ M + (c + 1) ^ e₀ * M := Nat.add_le_add hd hexp
    _ = ((c + 1) ^ e₀ + 1) * M := by ring
    _ ≤ ((c + 1) ^ e₀ + 1) * (M + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- **`HamCycle` is in `DTIME(2 ^ (n - 1) · poly(|encGraph G|))`** on multi-tape Turing machines,
where `n = G.distinctVertices.length` (`μ G = G.distinctVertices.length - 1`, `δ = 1`). -/
theorem decidableInExpTime :
    DecidableInExpTime HamCycle encGraph (fun G => G.distinctVertices.length - 1) 1 := by
  obtain ⟨e, h⟩ := exists_computableInO_heldKarpDecide_toTSP
  refine DecidableInExpTime.of_computableInO h
    (fun G => (heldKarpDecide_toTSP_eq_true_iff G).symm) 1 e fun G => ?_
  simp [Real.rpow_natCast]

end Cslib.Complexity.HamCycle
