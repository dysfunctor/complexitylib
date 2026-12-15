/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeShrinkData
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABSource
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedCDSource

/-!
# The fields of one shrinking stage

Every prepared word of a selected shrinking summand is read by the pieces of its field in
`ShrinkVertexStep.shrinkData`, on the hidden word and the received bits of the position.

## Main results

* `ShrinkVertexStep.read_recordPieces`: the field of each record reads its prepared word.
* `ShrinkVertexStep.read_demandPieces`, `ShrinkVertexStep.read_supplyPieces`: the padded demand
  and the incident supplies of each local map.
* `ShrinkVertexStep.read_oldOut`: the received bits handed to an old tensor of the fiber.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Recipe Geometry SixPartyLayout NativeMotifInput

section Lists

/-- Equal prepared words have equal bit lists. -/
theorem ofFn_snd_of_eq {a b : PreparedWord} (h : a = b) : List.ofFn a.2 = List.ofFn b.2 := by
  subst h
  rfl

/-- Transporting supply fields along a width equality keeps their bit lists. -/
theorem ofFn_cast_sourceFields {w w' : Supply → ℕ} (h : w = w') {p : Party}
    (x : SourceFields w p) (e : Incident p) :
    List.ofFn (cast (congrArg (fun w => SourceFields w p) h) x e) = List.ofFn (x e) := by
  subst h
  rfl

/-- A concatenation of lists given as a `flatMap` over `List.ofFn`. -/
theorem flatMap_ofFn {α β : Type} {u : ℕ} (g : Fin u → α) (f : α → List β) :
    (List.ofFn g).flatMap f = (List.ofFn fun i => f (g i)).flatten := by
  rw [List.flatMap_def, List.map_ofFn]
  rfl

/-- The block of copy `i` of a word of `u` equal blocks. -/
theorem drop_take_ofFn_const {u c : ℕ} (g : BitString (∑ _ : Fin u, c)) (i : Fin u) :
    ((List.ofFn g).drop (i.val * c)).take c = List.ofFn (sliceFields (fun _ => c) g i) := by
  rw [ofFn_eq_flatten_slices (fun _ => c) g]
  have := drop_take_flatten_ofFn_block (fun i => List.ofFn (sliceFields (fun _ => c) g i)) i
  simp only [List.length_ofFn] at this
  have off : Packing.offset (fun _ : Fin u => c) id i = i.val * c := by
    simp [Packing.offset_id_eq_sum]
  rw [off] at this
  exact this

/-- The native copy-major target is the padded old demand. -/
theorem ofFn_frameTarget {K : Type} (S : ShrinkGrid K) {u : ℕ} (old : Demand → ℕ)
    (z : Demand → Fin (S.resolution + 1))
    (p : Party) (x : BitString (targetWidth old p)) :
    List.ofFn (S.frameTarget (u := u) old z p x) =
      List.ofFn (BitString.zeroExtend
        (d' := ∑ _ : Fin u, targetWidth (fun e => S.power * (z e).val) p) x) := by
  rw [S.frameTarget_eq_pad, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Lists

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  {K : Type} [Field K] (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) (O : step.ShrinkOrders v)

local notation "wide" => WidthNetwork.width (step.inputNetwork N)
local notation "outWide" => WidthNetwork.width (step.outputNumbering.network term.network)
local notation "next" => cyclicTag (tagNumbers (tagBits (2 ^ j)))
local notation "eval" => step.preparedTerm N term S grid
local notation "fields" => step.shrinkFields N term S grid v O

/-- The values read by the recipe of a shrinking stage: the hidden word, then the received
bits of the position. -/
abbrev shrinkEnv (z : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString
      ((step.outputNumbering.network term.network).width e)) : Env :=
  (List.ofFn (step.hiddenWord N term v O.owners O.privOrder z), levelRec B v bits)

variable (z : step.PreparedHidden N term v)
  (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) → BitString
      ((step.outputNumbering.network term.network).width e))

local notation "env" => step.shrinkEnv N term v O z bits

theorem shrinkFields_getD (key : step.Records v) :
    (fields).getD (O.order key).val [] = step.recordPieces N term S grid v O key := by
  rw [shrinkFields, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

theorem recordPieces_inl (s : Fin out ⊕ Fin out) :
    step.recordPieces N term S grid v O (.inl s) = [step.recvPiece N term v s] := by
  rw [recordPieces]

theorem recordPieces_half (u : {u // step.place u = v}) (s : Fin (2 ^ j) ⊕ Fin (2 ^ j)) :
    step.recordPieces N term S grid v O (.inr (.inl (u, s))) = [step.halfPiece N v O u s] := by
  rw [recordPieces]

theorem resolve_recvPiece (F : List (List Piece)) (s : Fin out ⊕ Fin out) :
    (step.recvPiece N term v s).resolve F = (step.recvPiece N term v s).direct := rfl

omit [Field K] in
theorem resolve_halfPiece (F : List (List Piece)) (u : {u // step.place u = v})
    (s : Fin (2 ^ j) ⊕ Fin (2 ^ j)) :
    (step.halfPiece N v O u s).resolve F = (step.halfPiece N v O u s).direct := rfl

omit [Field K] in
theorem resolve_privPiece (F : List (List Piece))
    (x : (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
      Private step.layout a.val.2) :
    (step.privPiece N term v O x).resolve F = (step.privPiece N term v O x).direct := rfl

theorem readAll_recvPiece (s : Fin out ⊕ Fin out) :
    Src.readAll env (step.recvPiece N term v s).direct = List.ofFn (bits (B.halfArc v s)) := by
  unfold recvPiece
  rw [Piece.readAll_recv _ (levelRec_end B v bits s)]
  exact read_levelRec B v bits s

theorem readAll_halfPiece (u : {u // step.place u = v}) (s : Fin (2 ^ j) ⊕ Fin (2 ^ j)) :
    Src.readAll env (step.halfPiece N v O u s).direct =
      List.ofFn (step.geometry.oldSlot wide _ (z.1 (step.fiberEquiv v u)) s) := by
  unfold halfPiece
  rw [Piece.readAll_hid _ (by
    rw [length_hiddenWord]
    exact (step.halfOffset_end N v O.owners _ _).trans (Nat.le_add_right _ _))]
  refine (step.read_hiddenWord_half N term v O.owners O.privOrder z (O.owners u)
    (finSumFinEquiv s)).trans ?_
  have key : ∀ (u' : {u // step.place u = v}) (s' : Fin (2 ^ j) ⊕ Fin (2 ^ j)),
      u' = u → s' = s →
      List.ofFn (step.geometry.oldSlot wide _ (z.1 (step.fiberEquiv v u')) s') =
        List.ofFn (step.geometry.oldSlot wide _ (z.1 (step.fiberEquiv v u)) s) := by
    rintro _ _ rfl rfl
    rfl
  unfold ownerAt
  exact key (O.owners.symm (O.owners u)) (finSumFinEquiv.symm (finSumFinEquiv s))
    (O.owners.symm_apply_apply u) (finSumFinEquiv.symm_apply_apply s)

theorem readAll_privPiece
    (x : (a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
      Private step.layout a.val.2) :
    Src.readAll env (step.privPiece N term v O x).direct = List.ofFn (z.2 x.1 x.2) := by
  unfold privPiece
  rw [Piece.readAll_hid _ (by
    rw [length_hiddenWord]
    exact step.privOffset_end N term v O.owners O.privOrder _)]
  refine (step.read_hiddenWord_private N term v O.owners O.privOrder z (O.privOrder x)).trans ?_
  exact ofFn_congr_dep (fun x : (a : step.geometry.LocalSite step.layout
      (step.outputNumbering.nodes.symm v)) ×
    Private step.layout a.val.2 => z.2 x.1 x.2) (O.privOrder.symm_apply_apply x)

theorem sourceWord_recv (s : Fin out ⊕ Fin out) :
    (eval).sourceWord v z bits (.inl s) = ⟨_, bits (B.halfArc v s)⟩ := by
  cases s <;> rfl

theorem sourceWord_half (u : {u // step.place u = v}) (s : Fin (2 ^ j) ⊕ Fin (2 ^ j)) :
    (eval).sourceWord v z bits (.inr (.inl (u, s))) =
      ⟨_, step.geometry.oldSlot wide _ (z.1 (step.fiberEquiv v u)) s⟩ := by
  cases s <;> rfl

/-- A received record read through a slice. -/
theorem read_baseRecv (s : Fin out ⊕ Fin out) :
    Src.readAll env (baseField fields (O.order (.inl s)).val) =
      List.ofFn ((eval).sourceWord v z bits (.inl s)).2 := by
  rw [baseField, shrinkFields_getD, sourceWord_recv, recordPieces_inl, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, readAll_recvPiece]

/-- An old half-wire record read through a slice. -/
theorem read_baseHalf (u : {u // step.place u = v}) (s : Fin (2 ^ j) ⊕ Fin (2 ^ j)) :
    Src.readAll env (baseField fields (O.order (.inr (.inl (u, s)))).val) =
      List.ofFn ((eval).sourceWord v z bits (.inr (.inl (u, s)))).2 := by
  rw [baseField, shrinkFields_getD, sourceWord_half, recordPieces_half, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, readAll_halfPiece]

/-- A received record read through a slice, at any key of that form. -/
theorem read_baseRecv' (key : step.Records v) (s : Fin out ⊕ Fin out) (hk : key = .inl s) :
    Src.readAll env (baseField fields (O.order key).val) =
      List.ofFn ((eval).sourceWord v z bits key).2 := by
  subst hk
  exact step.read_baseRecv N term S grid v O z bits s

/-- An old half-wire record read through a slice, at any key of that form. -/
theorem read_baseHalf' (key : step.Records v) (u : {u // step.place u = v})
    (s : Fin (2 ^ j) ⊕ Fin (2 ^ j)) (hk : key = .inr (.inl (u, s))) :
    Src.readAll env (baseField fields (O.order key).val) =
      List.ofFn ((eval).sourceWord v z bits key).2 := by
  subst hk
  exact step.read_baseHalf N term S grid v O z bits u s

/-- A prepared word present at a key is its source word. -/
theorem sourceWord_of_prepare {key : step.Records v} {w : PreparedWord}
    (h : step.prepareWord N term v S grid z bits key = some w) :
    (eval).sourceWord v z bits key = w := by
  unfold PreparedContraction.sourceWord
  change (step.prepareWord N term v S grid z bits key).getD _ = _
  rw [h, Option.getD_some]

theorem readAll_zero_resolve (w : ℕ) :
    Src.readAll env ((Piece.zero w).resolve fields) = List.replicate w false :=
  Piece.readAll_zero _ w

variable (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))

/-- The padded demand of an A or B map. -/
theorem read_abPieces (outgoing : Bool) (partyEq : m.party = abParty outgoing) :
    Src.readAll env (fieldSrc fields (step.abPieces N term S grid v O m outgoing partyEq)) =
      List.ofFn (step.demandWord v N term (ContractionReads.actual _ _) z.1 m) ++
        List.replicate (step.demandPad N term S grid v m) false := by
  rw [readAll_fieldSrc, abPieces, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Piece.readAll_slice, readAll_zero_resolve, flatMap_ofFn]
  congr 1
  let oldWords := term.order.abWords wide (extendArgs z.1) m.motif outgoing
  have words : (List.ofFn fun i => Src.readAll env (baseField fields
      (O.order (step.abHalfKey v N term m outgoing partyEq i)).val)) =
      List.ofFn fun i => List.ofFn (oldWords i) := by
    refine congrArg List.ofFn (funext fun i => ?_)
    refine (step.read_baseHalf' N term S grid v O z bits _ _ _ rfl).trans ?_
    exact ofFn_snd_of_eq (step.sourceWord_abHalf v N term m outgoing S grid z bits partyEq i)
  have packed : (List.ofFn fun i => List.ofFn (oldWords i)).flatten =
      List.ofFn ((step.abTape v N term m).pack oldWords) := by
    exact (ofFn_sliceFields_symm (step.abTape v N term m).lengths fun i => oldWords i).symm
  rw [words, packed]
  have hp : 0 < 3 * quarter (2 ^ j) :=
    Nat.zero_lt_of_lt (term.order.motifOrder.symm m.motif).2.isLt
  have stop := (Packing.offset_add_le_sum
    (fun i => Fin.balancedBlockSize (step.abTape v N term m).extent (3 * quarter (2 ^ j)) i) id
    (term.order.motifOrder.symm m.motif).2).trans_eq
      (Fin.sum_balancedBlockSize (step.abTape v N term m).extent hp)
  have width := step.abDemand_width v N term m outgoing partyEq
  simp only at width
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega
  · intro b h₁ h₂
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    have bit := step.abDemand_bit v N term m outgoing z partyEq ⟨b, by simpa using h₂⟩
    exact bit.symm

/-- The padded demand of a C or D map. -/
theorem read_cdPieces (atC : Bool) (partyEq : m.party = cdParty atC) :
    Src.readAll env (fieldSrc fields (step.cdPieces N term S grid v O m atC partyEq)) =
      List.ofFn (step.demandWord v N term (ContractionReads.actual _ _) z.1 m) ++
        List.replicate (step.demandPad N term S grid v m) false := by
  rw [readAll_fieldSrc, cdPieces, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Piece.readAll_slice, readAll_zero_resolve, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.drop_zero]
  congr 1
  have half := step.read_baseHalf' N term S grid v O z bits (step.cdHalfKey v m atC partyEq)
    _ _ rfl
  rw [half, ofFn_snd_of_eq (step.sourceWord_cdHalf v m atC N term S grid z bits partyEq)]
  exact List.take_of_length_le (by simp)

/-- The padded demand of any local map. -/
theorem read_demandPieces :
    Src.readAll env (fieldSrc fields (step.demandPieces N term S grid v O m)) =
      List.ofFn (step.demandWord v N term (ContractionReads.actual _ _) z.1 m) ++
        List.replicate (step.demandPad N term S grid v m) false := by
  unfold demandPieces
  split
  · exact step.read_abPieces N term S grid v O z bits m _ _
  · exact step.read_abPieces N term S grid v O z bits m _ _
  · exact step.read_cdPieces N term S grid v O z bits m _ _
  · exact step.read_cdPieces N term S grid v O z bits m _ _
  all_goals
    rename_i hp
    rw [readAll_fieldSrc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      readAll_zero_resolve]
    have empty : List.ofFn (step.demandWord v N term (ContractionReads.actual _ _) z.1 m) = [] :=
      List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn, hp]; rfl)
    rw [empty, List.nil_append]

theorem recordPieces_demand :
    step.recordPieces N term S grid v O (step.partyKey v m (.inr (.inl ()))) =
      step.demandPieces N term S grid v O m := by
  obtain ⟨⟨⟨motif, st⟩, hs⟩, ⟨p, hp⟩⟩ := m
  change SixPartyLayout.site step.layout p = st at hp
  subst st
  rfl

theorem recordPieces_supply (e : Incident m.party) :
    step.recordPieces N term S grid v O (step.partyKey v m (.inr (.inr (.inl e)))) =
      step.supplyPieces N term v O m e := by
  obtain ⟨⟨⟨motif, st⟩, hs⟩, ⟨p, hp⟩⟩ := m
  change SixPartyLayout.site step.layout p = st at hp
  subst st
  rfl

/-- The demand record of a local map reads its native padded demand. -/
theorem read_demandRecord :
    Src.readAll env (fieldSrc fields
      (step.recordPieces N term S grid v O (step.partyKey v m (.inr (.inl ()))))) =
      List.ofFn ((eval).sourceWord v z bits (step.partyKey v m (.inr (.inl ())))).2 := by
  rw [recordPieces_demand, read_demandPieces,
    ofFn_snd_of_eq (step.sourceWord_of_prepare N term S grid v z bits
      (step.prepareWord_demand N term v S grid z bits m)),
    ofFn_frameTarget, ofFn_zeroExtend (grid.fits m.motif m.party)]
  rfl

/-- An incident supply of a local map reads its supply word. -/
theorem read_supplyPieces (e : Incident m.party) :
    Src.readAll env (fieldSrc fields (step.supplyPieces N term v O m e)) =
      List.ofFn (step.preparedMapSupply N term v z bits m e) := by
  unfold supplyPieces
  split
  · rename_i absorbed
    rw [readAll_fieldSrc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      resolve_privPiece, readAll_privPiece,
      step.preparedMapSupply_absorbed N term v z bits m e absorbed]
    rfl
  · rename_i shared
    rw [readAll_fieldSrc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Piece.readAll_slice, List.drop_zero, flatMap_ofFn]
    let widths := fun i => Fin.balancedBlockSize (term.width m.motif e.val)
      (keptCount (2 ^ j) out step.layout e.val) i
    have hsum : ∑ i, widths i = term.width m.motif e.val :=
      Fin.sum_balancedBlockSize _ (term.kept_pos ⟨e.val, shared⟩)
    have pieces : (List.ofFn fun i => Src.readAll env (baseField fields
        (O.order (step.incidentSlotKey v (step.geometry.mapPiece next
          (step.outputNumbering.nodes.symm v) m e i))).val)) =
        List.ofFn fun i => List.ofFn
          (sliceAtWidth widths hsum (step.preparedMapSupply N term v z bits m e) i) := by
      refine congrArg List.ofFn (funext fun i => ?_)
      refine (step.read_baseRecv' N term S grid v O z bits
        (step.incidentSlotKey v (step.geometry.mapPiece next (step.outputNumbering.nodes.symm v)
          m e i)) _ rfl).trans ?_
      have word := step.sourceWord_of_prepare N term S grid v z bits
        (step.prepare_mapPieceChild N term S grid v z bits m e i)
      have cut := step.geometry.localMapInput_mapPiece next (step.outputNumbering.nodes.symm v)
        m e i term.width term.kept_pos
        (step.packedArguments term v bits) z.2
      change sliceAtWidth widths hsum (step.preparedMapSupply N term v z bits m e) i =
        step.packedArguments term v bits
          (step.geometry.mapPiece next (step.outputNumbering.nodes.symm v) m e i) at cut
      rw [ofFn_snd_of_eq word]
      exact congrArg List.ofFn cut.symm
    rw [pieces, ← ofFn_eq_flatten_sliceAtWidth]
    exact List.take_of_length_le (by simp)

/-- An incident supply record of a local map reads its selected supply word. -/
theorem read_supplyRecord (e : Incident m.party) :
    Src.readAll env (fieldSrc fields
      (step.recordPieces N term S grid v O (step.partyKey v m (.inr (.inr (.inl e)))))) =
      List.ofFn ((eval).sourceWord v z bits (step.partyKey v m (.inr (.inr (.inl e))))).2 := by
  rw [recordPieces_supply, read_supplyPieces,
    ofFn_snd_of_eq (step.sourceWord_of_prepare N term S grid v z bits
      (step.prepareWord_mapSupply N term v S grid z bits m e))]
  exact (ofFn_cast_sourceFields (grid.width_eq m.motif) _ e).symm

omit m in
/-- The field of every immediate record reads its prepared word. -/
theorem read_recordPieces (key : step.Records v) :
    Src.readAll env (fieldSrc fields (step.recordPieces N term S grid v O key)) =
      List.ofFn ((eval).sourceWord v z bits key).2 := by
  match key with
  | .inl s =>
    rw [recordPieces_inl, sourceWord_recv, readAll_fieldSrc, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, resolve_recvPiece, readAll_recvPiece]
  | .inr (.inl (u, s)) =>
    rw [recordPieces_half, sourceWord_half, readAll_fieldSrc, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, resolve_halfPiece, readAll_halfPiece]
  | .inr (.inr ⟨⟨_, _, .inl ()⟩, _⟩) => rfl
  | .inr (.inr ⟨⟨p, mo, .inr (.inl ())⟩, owner⟩) =>
    exact step.read_demandRecord N term S grid v O z bits
      ⟨⟨(mo, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
  | .inr (.inr ⟨⟨p, mo, .inr (.inr (.inl e))⟩, owner⟩) =>
    exact step.read_supplyRecord N term S grid v O z bits
      ⟨⟨(mo, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩ e
  | .inr (.inr ⟨⟨p, mo, .inr (.inr (.inr e))⟩, owner⟩) =>
    rw [recordPieces, readAll_fieldSrc, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      resolve_privPiece, readAll_privPiece]
    rfl

omit m in
/-- The received bits of an old tensor of the fiber, on its old assignment, are read by the
half-wire pieces of that tensor. -/
theorem read_oldOut (u : {u // step.place u = v}) :
    levelRec A u.val ((eval).oldAssignment v z bits u) =
      Src.readAll env (fieldSrc fields
        (List.ofFn fun i => step.halfPiece N v O u (finSumFinEquiv.symm i))) := by
  rw [readAll_fieldSrc, flatMap_ofFn, levelRec]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => ?_))
  rw [resolve_halfPiece, readAll_halfPiece]
  have old := step.prepare_oldHalf N term S grid v u (finSumFinEquiv.symm i) z bits
  have word : (eval).sourceWord v z bits (step.halfKey v u (finSumFinEquiv.symm i)) =
      ⟨_, (eval).oldAssignment v z bits u (A.halfArc u.val (finSumFinEquiv.symm i))⟩ := by
    unfold PreparedContraction.sourceWord
    rw [old, Option.getD_some]
  exact (ofFn_snd_of_eq word).symm.trans
    (ofFn_snd_of_eq (step.sourceWord_half N term S grid v z bits u _))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
