/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedDemandRecord
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRoleOwners

/-!
# Read the true old half-wire of a prepared CD demand

C uses the thin end of the actual CD arc. D uses its other end. The oriented
old record at that endpoint is the very old value which the map demand pads.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout

variable {X T L : Type} {d : ℕ} [AddGroup T] {G : Geometry X T L d}

/-- The interior CD convention chooses C on true and D on false. -/
def cdParty (atC : Bool) : Party := if atC then .c else .d

/-- The physical old half-wire is incoming when the required endpoint is the routed one. -/
def cdIncoming (m : G.Motif) (atC : Bool) : Bool :=
  if atC then G.thick m.val else !G.thick m.val

/-- The actual representative of the selected old endpoint, including its incident slot. -/
def cdDart (m : G.Motif) (atC : Bool) : Dart X T L d :=
  if G.cdIncoming m atC then G.move m.val else m.val

/-- The CD argument owner is the same packed position as the party's map record. -/
theorem cdDart_owner (m : G.Motif) (atC first : Bool) :
    G.relocate first (oldPosition (G.cdDart m atC)) =
      G.roleSite first m (site first (cdParty atC)) := by
  rw [relocate_oldPosition]
  cases atC
  · have other : G.cdDart m false = G.otherEnd m := by
      cases hh : G.thick m.val <;> simp [cdDart, cdIncoming, otherEnd, hh]
    rw [other]
    rfl
  · have thin : G.cdDart m true = G.thinEnd m := rfl
    rw [thin, G.place_thinEnd]
    rfl

variable (O : G.BundleOrder) (w : Dart X T L d → ℕ)

/-- In the demand's field tuple, the CD input is a single physical half-wire. -/
theorem BundleOrder.fieldsAt_cd (hd : 0 < d) (x : (u : OldPosition X T L d) → G.OldArgs w u)
    (m : G.Motif) (atC : Bool) :
    (⟨targetWidth (O.demandAt w m) (cdParty atC),
      O.fieldsAt w hd (srcField x) (dstField x) m (cdParty atC)⟩ : PreparedWord) =
      if G.cdIncoming m atC then ⟨w (G.move.symm (G.move m.val)), dstField x (G.move m.val)⟩
      else ⟨w m.val, srcField x m.val⟩ := by
  let q := O.motifOrder.symm m
  have cd : O.cdArc q.fst q.snd = m.val :=
    congrArg Subtype.val (O.motifOrder.apply_symm_apply m)
  have transport (a b : Dart X T L d) (eq : a = b) (z : BitString (w a)) :
      (⟨w b, eq ▸ z⟩ : PreparedWord) = ⟨w a, z⟩ := by
    cases eq
    rfl
  have incoming (a : Dart X T L d) :
      (⟨w a, G.move.symm_apply_apply a ▸ dstField x (G.move a)⟩ : PreparedWord) =
        ⟨w (G.move.symm (G.move a)), dstField x (G.move a)⟩ :=
    transport _ _ (G.move.symm_apply_apply a) _
  let sideD (a : Dart X T L d) : PreparedWord :=
    ⟨w a, if G.thick a then srcField x a else G.move.symm_apply_apply a ▸ dstField x (G.move a)⟩
  let sideC (a : Dart X T L d) : PreparedWord :=
    ⟨w a, if G.thick a then G.move.symm_apply_apply a ▸ dstField x (G.move a) else srcField x a⟩
  cases atC
  · change sideD (O.cdArc q.fst q.snd) = _
    rw [cd]
    cases hh : G.thick m.val
    · simpa only [sideD, cdIncoming, hh, Bool.false_eq_true, Bool.not_false, ite_true, ite_false]
        using incoming m.val
    · simp [sideD, cdIncoming, hh]
  · change sideC (O.cdArc q.fst q.snd) = _
    rw [cd]
    cases hh : G.thick m.val
    · simp [sideC, cdIncoming, hh]
    · simpa only [sideC, cdIncoming, hh, ite_true] using incoming m.val

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout NativeMotifInput WordRAM

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
  (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
  (atC : Bool)

private def cdNumbering :=
  inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute

/-- The exact numbered endpoint dart used for the CD's old half-slot. -/
def cdEndpoint : Arc n (2 ^ j) (shrinkBits j r) :=
  step.cdNumbering.edges.symm (step.geometry.cdDart m.motif atC)

/-- The endpoint belongs to the selected numbered tensor fiber. -/
theorem cdEndpoint_owner (partyEq : m.party = cdParty atC) :
    step.place (BinaryLane.site (step.cdEndpoint v m atC)) = v := by
  rw [step.place_site]
  change step.outputNumbering.nodes
    (step.geometry.place step.layout (step.cdNumbering.edges (step.cdEndpoint v m atC))) = v
  rw [cdEndpoint, Equiv.apply_symm_apply, ← relocate_oldPosition, cdDart_owner,
    ← partyEq, m.roleSite_eq, Equiv.apply_symm_apply]

private def arcSlot (e : Arc n (2 ^ j) (shrinkBits j r)) : Fin (2 ^ j) :=
  let ((_, slot), _) := e
  slot

/-- The demand reads the actual incoming or outgoing record of that old endpoint. -/
def cdHalfKey (partyEq : m.party = cdParty atC) : step.Records v :=
  let e := step.cdEndpoint v m atC
  let slot := arcSlot e
  step.halfKey v ⟨BinaryLane.site e, step.cdEndpoint_owner v m atC partyEq⟩
    (if step.geometry.cdIncoming m.motif atC then .inr slot else .inl slot)

private theorem arcSlot_eq (e : Arc n (2 ^ j) (shrinkBits j r)) :
    incidentSlot (step.cdNumbering.edges e) = arcSlot e := by
  obtain ⟨⟨xx, k⟩, lane⟩ := e
  rfl

variable (t : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j))

private theorem orientedOwner
    (owner : step.geometry.relocate step.layout (oldPosition t) =
      step.outputNumbering.nodes.symm v) :
    step.place (BinaryLane.site (step.cdNumbering.edges.symm t)) = v := by
  rw [step.place_site]
  change step.outputNumbering.nodes
    (step.geometry.place step.layout (step.cdNumbering.edges (step.cdNumbering.edges.symm t))) = v
  rw [Equiv.apply_symm_apply, ← relocate_oldPosition, owner, Equiv.apply_symm_apply]

/-- The canonical prepared record of an oriented old dart at the selected tensor. -/
def orientedHalfKey (incoming : Bool)
    (owner : step.geometry.relocate step.layout (oldPosition t) =
      step.outputNumbering.nodes.symm v) : step.Records v :=
  let e := step.cdNumbering.edges.symm t
  let slot := arcSlot e
  step.halfKey v ⟨BinaryLane.site e, step.orientedOwner v t owner⟩
    (if incoming then .inr slot else .inl slot)

variable {K : Type} [Field K] (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (h : step.PreparedHidden N term v)
  (bits : (a : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
    BitString ((step.outputNumbering.network term.network).width a))

/-- A canonical old record reads the chosen side of its actual old dart. -/
theorem sourceWord_orientedHalf (incoming : Bool)
    (owner : step.geometry.relocate step.layout (oldPosition t) =
      step.outputNumbering.nodes.symm v) :
    let eval := step.preparedTerm N term S grid
    let w := (step.inputNetwork N).width
    let x := extendArgs h.1
    eval.sourceWord v h bits (step.orientedHalfKey v t incoming owner) =
      if incoming then ⟨w (step.geometry.move.symm t), dstField x t⟩
      else ⟨w t, srcField x t⟩ := by
  intro eval w x
  let e := step.cdNumbering.edges.symm t
  let u := (⟨BinaryLane.site e, step.orientedOwner v t owner⟩ : {z // step.place z = v})
  let slot := arcSlot e
  have numbered : step.cdNumbering.edges e = t := step.cdNumbering.edges.apply_symm_apply t
  have uEq : step.fiberEquiv v u = ⟨oldPosition t, owner⟩ := by
    apply Subtype.ext
    change step.cdNumbering.nodes (BinaryLane.site e) = oldPosition t
    rw [← step.cdNumbering.source_eq, numbered]
  have slotEq : incidentSlot t = slot := numbered ▸ step.arcSlot_eq e
  change eval.sourceWord v h bits (step.halfKey v u (if incoming then .inr slot else .inl slot)) = _
  have assigned : step.geometry.relocate step.layout (oldPosition t) =
      step.outputNumbering.nodes.symm v := owner
  cases incoming with
  | false =>
    change (⟨_, (h.1 (step.fiberEquiv v u)).1 slot⟩ : PreparedWord) = ⟨w t, srcField x t⟩
    rw [uEq, ← slotEq]
    obtain ⟨⟨xx, k⟩, lane⟩ := t
    change (⟨_, (h.1 ⟨(xx, lane), assigned⟩).1 k⟩ : PreparedWord) =
      ⟨_, (extendArgs h.1 (xx, lane)).1 k⟩
    have assign : step.geometry.relocate step.layout (xx, lane) =
        step.outputNumbering.nodes.symm v := assigned
    simp only [extendArgs, assign, dite_true]
  | true =>
    change (⟨_, (h.1 (step.fiberEquiv v u)).2 slot⟩ : PreparedWord) =
      ⟨w (step.geometry.move.symm t), dstField x t⟩
    rw [uEq, ← slotEq]
    obtain ⟨⟨xx, k⟩, lane⟩ := t
    change (⟨_, (h.1 ⟨(xx, lane), assigned⟩).2 k⟩ : PreparedWord) =
      ⟨_, (extendArgs h.1 (xx, lane)).2 k⟩
    have assign : step.geometry.relocate step.layout (xx, lane) =
        step.outputNumbering.nodes.symm v := assigned
    simp only [extendArgs, assign, dite_true]

/-- The literal old half-wire record contains exactly the unpadded CD argument at this party. -/
theorem sourceWord_cdHalf (partyEq : m.party = cdParty atC) :
    let eval := step.preparedTerm N term S grid
    let old := term.order.demandAt (step.inputNetwork N).width m.motif
    eval.sourceWord v h bits (step.cdHalfKey v m atC partyEq) =
      ⟨targetWidth old m.party,
        step.demandWord v N term (ContractionReads.actual _ _) h.1 m⟩ := by
  intro eval old
  let w := (step.inputNetwork N).width
  let x := extendArgs h.1
  have assigned : step.geometry.relocate step.layout
      (oldPosition (step.geometry.cdDart m.motif atC)) =
        step.outputNumbering.nodes.symm v := by
    rw [cdDart_owner, ← partyEq, m.roleSite_eq]
  have demand :
      (⟨targetWidth old m.party, step.demandWord v N term (ContractionReads.actual _ _) h.1 m⟩ :
        PreparedWord) =
      if step.geometry.cdIncoming m.motif atC then
        ⟨w (step.geometry.move.symm (step.geometry.move m.motif.val)),
          dstField x (step.geometry.move m.motif.val)⟩
      else ⟨w m.motif.val, srcField x m.motif.val⟩ := by
    change (⟨targetWidth old m.party, term.order.fieldsAt w term.degree_pos (srcField x)
      (dstField x) m.motif m.party⟩ : PreparedWord) = _
    rw [partyEq]
    exact Geometry.BundleOrder.fieldsAt_cd term.order w term.degree_pos x m.motif atC
  rw [demand]
  have reads := step.sourceWord_orientedHalf v (step.geometry.cdDart m.motif atC)
    N term S grid h bits (step.geometry.cdIncoming m.motif atC) assigned
  change eval.sourceWord v h bits (step.cdHalfKey v m atC partyEq) = _ at reads
  refine reads.trans ?_
  by_cases incoming : step.geometry.cdIncoming m.motif atC
  · have dart : step.geometry.cdDart m.motif atC = step.geometry.move m.motif.val :=
      ite_eq_left incoming
    simp only [ite_eq_left incoming]
    exact congrArg (fun a => (⟨w (step.geometry.move.symm a), dstField x a⟩ : PreparedWord)) dart
  · have dart : step.geometry.cdDart m.motif atC = m.motif.val := ite_eq_right incoming
    simp only [ite_eq_right incoming]
    exact congrArg (fun a => (⟨w a, srcField x a⟩ : PreparedWord)) dart

variable (partyEq : m.party = cdParty atC)

local notation "eval" => step.preparedTerm N term S grid
local notation "old" => term.order.demandAt (WidthNetwork.width (step.inputNetwork N)) m.motif
local notation "padded" =>
  gridCopies old S.resolution S.power *
    targetWidth (fun e => S.power * Fin.val (grid.direction m.motif e)) m.party
local notation "demand" => step.partyKey v m (Sum.inr (Sum.inl ()))
local notation "half" => step.cdHalfKey v m atC partyEq

/-- The CD field producer copies the actual old-half prefix and clears its padding. -/
theorem cdDemandRecord_exec {w count : ℕ} (order : step.Records v ≃ Fin count)
    (mem : ℕ → ℕ) (one : Fits w 1) :
    let raw := (eval).sourceAddress v h bits order (order half)
    let dst := (eval).sourceAddress v h bits order (order demand)
    (∀ j : Fin (targetWidth old m.party),
      mem (raw + j.val) = (eval).sourceMemory v h bits order (raw + j.val)) →
    raw + targetWidth old m.party ≤ dst → Fits w (dst + padded) →
    ∃ y, ExecWithin w RotationMap.NativeRefreshPadding.code
      (RotationMap.NativeRefreshPadding.initial raw dst (targetWidth old m.party) padded mem) y
        (7 * targetWidth old m.party + 4 * (padded - targetWidth old m.party) + 6) ∧
      (∀ j : Fin padded, y.mem (dst + j.val) = (eval).sourceMemory v h bits order (dst + j.val)) ∧
      ∀ a, a < dst ∨ dst + padded ≤ a → y.mem a = mem a := by
  intro raw dst oldReads before fit
  have halfWord := step.sourceWord_cdHalf v m atC N term S grid h bits partyEq
  let word := step.demandWord v N term (ContractionReads.actual _ _) h.1 m
  obtain ⟨_, halfBits⟩ := (eval).sourceMemory_word v h bits order half word halfWord
  exact step.demandRecord_exec N term S grid v h bits m order raw mem
    (fun j => (oldReads j).trans (halfBits j)) one before fit

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
