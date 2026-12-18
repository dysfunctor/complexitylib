/-
Copyright (c) 2026 Luka Uljaj, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luka Uljaj, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Direct
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Routing
import CslibFrontier.Foundations.Data.List.NodupFlatMap

/-!
# Installing the routed literal and variable couplings

Adapted from Luka Uljaj's rolling-die-np, commit
e66bec0db4b21567cfb6b5411a1b718ccc0cec54, DiceReduction/PlesnikRouted.lean.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

variable {A V : Type} {m n r k : ℕ}
open SlotGraph Base

/-- The ordered, disjoint lane pairs crossing in each relay column. -/
@[expose] def scheduleLayers (F : Formula n) : List (List Nat) :=
  layers (occurrences F) (grouped F)

/-- Bottom-to-top order of the occurrence wires after the first k columns. -/
@[expose] def orderAt (F : Formula n) (k : Nat) : List (Occurrence F) :=
  route ((scheduleLayers F).take k).flatten (occurrences F)

private theorem occurrence_order_nodup (F : Formula n) : (occurrences F).Nodup :=
  List.nodup_flatMap_map (List.nodup_finRange F.length) (fun _ => List.nodup_finRange 3)
    (fun _ _ _ _ eq => Prod.mk.inj eq)

/-- A routing layer lists each occurrence once. -/
theorem orderAt_nodup (F : Formula n) (j : ℕ) : (orderAt F j).Nodup :=
  (route_perm _ _).nodup_iff.mpr (occurrence_order_nodup F)

/-- The number of relay columns in the parallel layout. -/
@[expose] def columns (F : Formula n) : Nat := (scheduleLayers F).length

theorem columns_eq (F : Formula n) : columns F = 2 * (3 * F.length) + 1 := by
  simp [columns, scheduleLayers, length_layers, occurrences, List.length_flatMap,
    List.map_const', Nat.mul_comm]

theorem final_order (F : Formula n) : orderAt F (columns F) = grouped F := by
  rw [orderAt, columns, List.take_length]
  exact route_layers (grouped_perm F).symm

/-- Every occurrence is present in each column's lane order. -/
theorem mem_orderAt (F : Formula n) (k : Nat) (o : Occurrence F) : o ∈ orderAt F k :=
  (route_perm _ _).mem_iff.mpr (occurrences_all F o)

/-- Every column order has one lane for each of the three literal occurrences per clause. -/
theorem orderAt_length (F : Formula n) (k : Nat) : (orderAt F k).length = 3 * F.length := by
  rw [orderAt, (route_perm _ _).length_eq]
  simp [occurrences, List.length_flatMap, List.map_const', Nat.mul_comm]

/-- The final grouping contains one lane for each literal occurrence. -/
theorem grouped_length (F : Formula n) : (grouped F).length = 3 * F.length :=
  final_order F ▸ orderAt_length F (columns F)

/-- The odd number of relay columns ends with a downward traversal. Stations are listed in
    the host cycle's actual order: first column top-to-bottom, next
    bottom-to-top, continuing in alternation. -/
@[expose] def serpent (F : Formula n) (j : Fin (columns F)) :=
  if j.val % 2 = 0 then (orderAt F (j.val + 1)).reverse else orderAt F (j.val + 1)

/-- The host traversal reverses direction in the next column. -/
theorem successor_column_parity (j : ℕ) : ((j + 1) % 2 == 0) = !(j % 2 == 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
  omega

/-- A column contains one station per occurrence, in either traversal direction. -/
theorem serpent_length (F : Formula n) (j : Fin (columns F)) :
    (serpent F j).length = 3 * F.length := by
  unfold serpent
  split <;> simp [orderAt_length]

/-- Relay coordinates in column order and in the traversal order within each column. -/
@[expose] def relayNames (F : Formula n) : List (Fin (columns F) × Occurrence F) :=
  (List.finRange (columns F)).flatMap (fun j => (serpent F j).map (j,·))

theorem relay_count (F : Formula n) : (relayNames F).length = columns F * (3 * F.length) := by
  simp [relayNames, List.length_flatMap, serpent_length, List.map_const']

/-- Branch labels for the clause, relay, variable and spare stations of the routed graph. -/
abbrev Name (F : Formula n) := Base.Branch F.length (relayNames F).length n

/-- A relay is allocated for every occurrence in each column. -/
theorem mem_relayNames (F : Formula n) (j : Fin (columns F)) (o : Occurrence F) :
    (j, o) ∈ relayNames F := by
  have mem : o ∈ serpent F j := by
    unfold serpent
    split <;> simp [mem_orderAt]
  exact List.mem_flatMap.mpr
    ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨o, mem, rfl⟩⟩

/-- The index of an occurrence’s relay in the specified column. -/
@[expose]
def relayId (F : Formula n) (j : Fin (columns F)) (o : Occurrence F) : Fin (relayNames F).length :=
  ⟨(relayNames F).idxOf (j, o), List.idxOf_lt_length_of_mem (mem_relayNames F j o)⟩

theorem relay_lookup (F : Formula n) (j : Fin (columns F)) (o : Occurrence F) :
    (relayNames F)[(relayId F j o).val] = (j, o) := by
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem (l := relayNames F) (h := (relayId F j o).isLt)]
  exact List.getElem?_idxOf (mem_relayNames F j o)

/-- The previous branch for an occurrence, starting at its literal site before column zero. -/
@[expose] def prior (F : Formula n) (j : Fin (columns F)) (o : Occurrence F) : Name F :=
  if h:j.val = 0 then .literal o.1 o.2 else .relay (relayId F ⟨j.val-1, by omega⟩ o)

/-- The index of the final routing column before the variable connections. -/
@[expose] def lastCol (F : Formula n) : Fin (columns F) := ⟨columns F-1, by rw [columns_eq]; omega⟩

/-- The final column is at the even index after all relay exchanges. -/
theorem lastCol_val (F : Formula n) : (lastCol F).val = 6 * F.length := by
  simp only [lastCol, columns_eq, Nat.add_sub_cancel]
  omega

/-- The outgoing layer of the last column is the final routing layer. -/
theorem lastCol_succ (F : Formula n) : (lastCol F).val + 1 = columns F := by
  rw [lastCol_val, columns_eq]
  omega

/-- The final column is at or after every indexed relay column. -/
theorem column_le_lastCol (F : Formula n) (j : Fin (columns F)) :
    j.val ≤ (lastCol F).val := by
  have hj := j.isLt
  have last := lastCol_succ F
  omega

/-- The final column is traversed downward. -/
theorem lastCol_even (F : Formula n) : (lastCol F).val % 2 = 0 := by
  rw [lastCol_val]
  omega

/-- The last column outputs the signed-variable lane order. -/
theorem orderAt_lastCol (F : Formula n) : orderAt F ((lastCol F).val + 1) = grouped F := by
  rw [lastCol_succ, final_order]

/-- The XOR coupling joining an occurrence’s previous branch to its relay in this column. -/
@[expose]
def spanLink (F : Formula n) (j : Fin (columns F)) (o : Occurrence F) : Coupling (Name F) :=
  ((prior F j o, false), (.relay (relayId F j o), true))

/-- The XOR coupling joining an occurrence’s last relay to its signed variable branch. -/
@[expose] def fanLink (F : Formula n) (o : Occurrence F) : Coupling (Name F) :=
  ((.relay (relayId F (lastCol F) o), false), (.variable (target F o).1 (target F o).2, true))

/-- Convert one column piece into a single XOR or a crossing of two XORs. -/
@[expose] def pieceOp (flipUpper : Bool) (join : A → Coupling V) : ColumnPiece A → Patch V
  | .straight a => .single (join a)
  | .crossing a b => .crossing (join a) (if flipUpper then (join b).swap else join b)

/-- A piece uses both slots of each incoming lane. Only the upper coupling's order can change. -/
theorem pieceOp_ports_perm (flip : Bool) (join : A → Coupling V) (piece : ColumnPiece A) :
    (pieceOp flip join piece).ports.Perm
      (piece.before.flatMap fun o => [(join o).1, (join o).2]) := by
  cases piece with
  | straight => rfl
  | crossing =>
    cases flip
    · rfl
    · exact List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap _ _ []))

/-- Install a patch for each straight or crossing piece of the column. -/
@[expose] def slabOps (flipUpper : Bool) (join : A → Coupling V) (ks : List Nat) (xs : List A) :
    List (Patch V) :=
  (columnPieces ks xs).map (pieceOp flipUpper join)

/-- A slab uses the two slots of each incoming lane exactly once.
A crossing may exchange the order of its second coupling's two ports. -/
theorem slabOps_ports_perm (flip : Bool) (join : A → Coupling V) (ks : List Nat) (xs : List A) :
    ((slabOps flip join ks xs).flatMap Patch.ports).Perm
      (xs.flatMap fun o => [(join o).1, (join o).2]) := by
  rw [slabOps, List.flatMap_map]
  conv_rhs => rw [← columnPieces_before ks xs, List.flatMap_assoc]
  apply List.Perm.flatMap_left
  exact fun piece _ => pieceOp_ports_perm flip join piece

/-- A patch property that holds on each piece exactly when it holds on the incoming lanes
lifts to the whole column. -/
theorem forall_slabOps_iff (flip : Bool) (join : A → Coupling V) (ks : List Nat) (xs : List A)
    {P : Patch V → Prop} {Q : A → Prop}
    (h : ∀ piece, P (pieceOp flip join piece) ↔ ∀ a ∈ piece.before, Q a) :
    (∀ op ∈ slabOps flip join ks xs, P op) ↔ ∀ a ∈ xs, Q a := by
  simp only [slabOps, List.forall_mem_map, h, ← List.forall_mem_flatMap, columnPieces_before]

private theorem flip_agrees {p : V → Bool} (c : Coupling V) :
    agrees p c.swap ↔ agrees p c := by
  unfold agrees
  by_cases a : selected p c.1 <;> by_cases b : selected p c.2 <;> simp [a, b]

private theorem slab_sem {p : V → Bool} (flip : Bool) (join : A → Coupling V)
    (ks : List Nat) (xs : List A) :
    (∀ op ∈ slabOps flip join ks xs, op.Satisfied p) ↔ ∀ a ∈ xs, agrees p (join a) := by
  apply forall_slabOps_iff
  intro piece
  cases piece <;> cases flip <;> simp [pieceOp, Patch.Satisfied, ColumnPiece.before, flip_agrees]

private theorem slab_valid (flip : Bool) (join : A → Coupling V)
    (different : ∀ a, (join a).1 ≠ (join a).2) (ks : List Nat) (xs : List A) :
    ∀ op ∈ slabOps flip join ks xs, op.Valid := by
  intro op hop
  obtain ⟨piece, _, rfl⟩ := List.mem_map.mp hop
  cases piece <;> exact different _

/-- Attach slabs in left-to-right order. Each slab processes the occurrence
    lanes bottom-to-top. Install the final fan in reverse target bucket order:
    each newly inserted connector touches the shared variable slot immediately
    after its source, so the exposed fan ports end up in forward vertical order.
    Finish with the variable complement lines and the fresh pair's line. -/
@[expose] def routedProgram (F : Formula n) : List (Patch (Name F)) :=
  ((List.finRange (columns F)).flatMap fun j =>
    slabOps (j.val % 2 == 0) (spanLink F j)
      ((scheduleLayers F)[j.val]?.getD []) (orderAt F j.val)) ++
    ((grouped F).reverse.map fun o => .single (fanLink F o)) ++
    ((List.finRange n).map fun x => .single (variableLink x)) ++ [.single spareLink]

theorem routed_valid (F : Formula n) : ∀ op ∈ routedProgram F, op.Valid := by
  intro op stored
  simp only [routedProgram, List.mem_append, List.mem_map, List.mem_singleton,
    List.mem_flatMap] at stored
  rcases stored with ((⟨j, _, sj⟩|⟨_, _, rfl⟩)|⟨_, _, rfl⟩)|rfl
  · exact slab_valid _ _ (fun o eq => Bool.noConfusion (congrArg Prod.snd eq)) _ _ op sj
  all_goals intro eq; cases eq

private theorem opposite_slot (p : A → Bool) (u v : A) :
    agrees p ((u, false), (v, true)) ↔ p u = p v := by
  dsimp [agrees, selected]
  cases p u <;> cases p v <;> decide

/-- The assignment agrees along every occurrence route and satisfies variable consistency. -/
private def RoutedLinks (F : Formula n) (p : Name F → Bool) : Prop :=
  (∀ j o, p (prior F j o) = p (.relay (relayId F j o))) ∧
  (∀ o, p (.relay (relayId F (lastCol F) o)) = p (.variable (target F o).1 (target F o).2)) ∧
    VarConsistency p

private theorem program_checks (F : Formula n) (p : Name F → Bool) :
    (∀ op ∈ routedProgram F, op.Satisfied p) ↔ RoutedLinks F p := by
  simp only [routedProgram, List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton,
    List.forall_mem_flatMap]
  have bridge (j : Fin (columns F)) : (∀ op ∈ slabOps (j.val % 2 == 0) (spanLink F j)
    ((scheduleLayers F)[j.val]?.getD []) (orderAt F j.val), op.Satisfied p)
      ↔ ∀ o ∈ orderAt F j.val, p (prior F j o) = p (.relay (relayId F j o)) := by
    rw [slab_sem]; simp only [spanLink, opposite_slot]
  constructor
  · rintro ⟨⟨⟨slab, fan⟩, var⟩, dummy⟩
    refine ⟨fun j o => (bridge j).mp (slab j (List.mem_finRange j)) o (mem_orderAt F _ _),
      fun o => (opposite_slot _ _ _).mp
        (fan o (List.mem_reverse.mpr ((grouped_perm F).mem_iff.mpr (occurrences_all F o)))),
      fun x => (variable_link_iff _ _).mp (var x (List.mem_finRange x)),
        (spare_link_iff _).mp dummy⟩
  · rintro ⟨slab, fan, var, dummy⟩
    exact ⟨⟨⟨fun j _ => (bridge j).mpr (fun o _ => slab j o), fun o _ => (opposite_slot _ _
      _).mpr (fan o)⟩,
        fun x _ => (variable_link_iff _ _).mpr (var x)⟩, (spare_link_iff _).mpr dummy⟩

private theorem routed_modes (F : Formula n) :
    (∃ p : Name F → Bool, ClausesHold p ∧ RoutedLinks F p) ↔ ∃ v, satisfies v F := by
  rw [←formula_modes F (relayNames F).length]
  constructor
  · rintro ⟨p, h, slab, fan, var⟩
    have carry (k : Nat) (hk : k < columns F) (o : Occurrence F) :
        p (.literal o.1 o.2) = p (.relay (relayId F ⟨k, hk⟩ o)) := by
      induction k with
      | zero => simpa [prior] using slab ⟨0, hk⟩ o
      | succ k ih =>
        exact (ih (by omega)).trans (by simpa [prior] using slab ⟨k + 1, hk⟩ o)
    exact ⟨p, h, fun o => (carry _ (lastCol F).isLt o).trans (fan o), var⟩
  · rintro ⟨p, h, links, var⟩
    let q : Name F → Bool
      | .relay i => let o := ((relayNames F)[i.val]).2; p (.literal o.1 o.2)
      | x => p x
    have relay (j) (o) : q (.relay (relayId F j o)) = p (.literal o.1 o.2) := by simp [q,
      relay_lookup]
    refine ⟨q, h,?_,?_, var⟩
    · intro j o
      rw [relay]; unfold prior;split <;> first | rfl | exact relay _ _
    · intro o
      exact (relay _ o).trans (links o)

/-- The routed slot graph and the inclusion of its original station vertices. -/
@[expose]
def routedGraph (F : Formula n) := patchProgram (base F.length (relayNames F).length n) vertex
  (routedProgram F)

theorem routed_hamiltonian (F : Formula n) :
    Tour.HamiltonianCycle (routedGraph F).graph.adj (routedGraph F).graph.root ↔ ∃ v,
      satisfies v F := by
  exact (graph_iff_modes (m := F.length) (r := (relayNames F).length) (n := n) (routedProgram F)
    (routed_valid F)).trans
    ((exists_congr (fun p => and_congr_right (fun _ => program_checks F p))).trans (routed_modes F))

end Cslib.Complexity.Plesnik.Layout
