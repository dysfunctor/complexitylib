/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIterationPrivateCharge
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSiteRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedMaskedChoice
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryIterationPrivateCharge
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedFiberGuess
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshOriginalPorts
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSiteTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedSupplyOffsets
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedMaskedChoice
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalFieldTape

/-! # Compact hidden half-wires at a selected refresh boundary -/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Finset WordRAM RotationMap PortRefresh SixPartyLayout NativeMotifInput
open NativeOwnerSchedule ShrinkVertexStep ShrinkVertexStep.NativeChildSiteTape
open PlacementTable.NativeOrdered

variable {K D : Type} {n p r d₀ pad final : ℕ}
  (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
  (next : NativeOwnerSchedule.Path ((n * 2 ^ p) * 2 ^ r) final) (v : Fin final)

local notation "Pre" => NumberedPosition n (p + r)
local notation "Post" => NumberedPosition (n * 2 ^ p) r
local notation "Side" => Fin (2 ^ p) ⊕ Fin (2 ^ p)
local notation "restored" => vertices L ports hn nl slots
local notation "hiddenAt" => HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots)

/-- The two halves of each pre-refresh site occupy one consecutive pointer row. -/
@[expose] def halfChoiceTape : FieldTape (Pre × Side) ((n * 2 ^ (p + r)) * (2 ^ p + 2 ^ p)) :=
  orientedHalfTape N

local notation "halves" => halfChoiceTape L N
local notation "active" => (fun q : Pre × Side => next.owns v (restored (Prod.fst q)))

open Classical in
/-- Only sites restored into the selected terminal owner's fiber consume private bits. -/
noncomputable def fiberHalfTape := RestrictedGuess.tape halves active

local notation "compact" => fiberHalfTape L N ports hn nl slots next v

/-- The tape charges the exact selected refresh bits and counts both orientations separately. -/
theorem fiberHalfTape_extent :
    (compact).extent = refreshPrivateBits L N ports hn nl slots next v := by
  classical
  have localWidth (u : Pre) :
      (∑ side : Side, N.width (L.halfArc u side)) =
        refreshPortBits L N ports hn nl slots (restored u) := by
    let zero : hiddenAt (restored u) := ⟨fun _ _ => false, fun _ _ => false⟩
    rw [Fintype.sum_sum_type, ← sum_add_distrib]
    unfold refreshPortBits
    apply sum_congr rfl
    intro k _
    exact congrArg₂ (· + ·)
      (congrArg Sigma.fst (original_departure u k zero))
      (congrArg Sigma.fst (original_arrival u k zero))
  change (∑ i, (RestrictedGuess.tape halves active).lengths i) = _
  rw [← ((halves).order.sum_comp (fun i => (RestrictedGuess.tape halves active).lengths i))]
  simp only [FieldTape.lengths, RestrictedGuess.tape, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  unfold refreshPrivateBits
  rw [sum_filter, ← (restored).sum_comp]
  apply sum_congr rfl
  intro u _
  by_cases h : next.owns v (restored u)
  · simpa only [ite_eq_left h, halfChoiceTape, orientedHalfTape] using localWidth u
  · simp only [h, ite_false, sum_const_zero]

/-- Each contributing restored site supplies precisely its two independently chosen half-lists. -/
abbrev FiberHalfChoice := (u : {u : Post // next.owns v u}) → hiddenAt u.val

variable (choice : FiberHalfChoice L N ports hn nl slots next v)

open Classical in
/-- The earlier site's actual recursive argument, extended by zero outside the owner fiber. -/
noncomputable def fiberHalfArgument (u : Pre) (e : Arc n (2 ^ p) (p + r)) :
    BitString (N.width e) :=
  if h : next.owns v (restored u) then
    originalArguments L N hn nl slots (restored u) (choice ⟨restored u, h⟩) e
  else fun _ => false

local notation "argument" => fiberHalfArgument L N ports hn nl slots next v choice
local notation "words" => (fun q : Pre × Side => argument (Prod.fst q)
  (L.halfArc (Prod.fst q) (Prod.snd q)))

open Classical in
/-- The private input packs the actual outgoing and incoming refresh half-words. -/
noncomputable def fiberHalfBits : BitString (compact).extent :=
  (compact).pack (RestrictedGuess.word halves active words)

/-- The full half-word tape and its prefix pointers supply every pre-refresh child's source,
including the deterministic zero assignment for an inactive site. -/
theorem source_of_halfChoice {payload pointers limit : ℕ} (u : Pre) (mem : ℕ → ℕ)
    (packed : ChoiceTapeAt ((halves).pack words) payload mem)
    (ptr : ∀ q : Pre × Side, mem (pointers + ((halves).order q).val) =
      payload + ((halves).slice q).start)
    (before : payload + (halves).extent ≤ limit) :
    Source N u (argument u)
      (pointers + (positionNumber n (p + r) u).val * (2 ^ p + 2 ^ p)) limit mem := by
  have pointer (i : Fin (2 ^ p + 2 ^ p)) :
      mem (pointers + (positionNumber n (p + r) u).val * (2 ^ p + 2 ^ p) + i.val) =
        payload + ((halves).slice (u, finSumFinEquiv.symm i)).start := by
    have ordinal : ((halves).order (u, finSumFinEquiv.symm i)).val =
        (positionNumber n (p + r) u).val * (2 ^ p + 2 ^ p) + i.val := by
      change (finProdFinEquiv ((positionNumber n (p + r)) u,
        finSumFinEquiv (finSumFinEquiv.symm i))).val = _
      rw [Equiv.apply_symm_apply]
      change _ + _ * _ = _ * _ + _
      ac_rfl
    simpa only [ordinal, Nat.add_assoc] using ptr (u, finSumFinEquiv.symm i)
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [pointer, Nat.add_assoc]
    exact (Nat.add_le_add_left ((halves).slice (u, finSumFinEquiv.symm i)).endpoint _).trans before
  · intro i b
    rw [pointer]
    exact ChoiceTapeAt.read halves words packed (u, finSumFinEquiv.symm i) b
  · intro e off b
    unfold fiberHalfArgument
    split
    · exact original_offsite u _ e off b
    · rfl

/-- The compact tape distinguishes every contributing hidden assignment, including empty fields. -/
theorem fiberHalfBits_injective :
    Function.Injective (fiberHalfBits L N ports hn nl slots next v) := by
  classical
  intro a b same
  let value (h : FiberHalfChoice L N ports hn nl slots next v) (q : Pre × Side) :
      BitString ((halves).width q) :=
    fiberHalfArgument L N ports hn nl slots next v h q.1 (L.halfArc q.1 q.2)
  have fields : value a = value b :=
    RestrictedGuess.words_eq halves active same (by
      intro q off
      simp only [value, fiberHalfArgument, dite_eq_right off]
      rfl)
  funext site
  obtain ⟨x, live⟩ := site
  obtain ⟨u, rfl⟩ := (restored).surjective x
  have atSide (side : Side) :
      (⟨_, originalArguments L N hn nl slots (restored u) (a ⟨restored u, live⟩)
        (L.halfArc u side)⟩ : PreparedWord) =
      ⟨_, originalArguments L N hn nl slots (restored u) (b ⟨restored u, live⟩)
        (L.halfArc u side)⟩ := by
    have eq := congrFun fields (u, side)
    simp only [value, fiberHalfArgument, dite_eq_left live] at eq
    exact congrArg (Sigma.mk _) eq
  apply Prod.ext
  · funext k
    exact eq_of_heq (Sigma.mk.inj ((original_departure u k _).symm.trans
      ((atSide (.inl k)).trans (original_departure u k _)))).2
  · funext k
    exact eq_of_heq (Sigma.mk.inj ((original_arrival u k _).symm.trans
      ((atSide (.inr k)).trans (original_arrival u k _)))).2

/-- Every literal of the charged refresh extent encodes a real hidden half-wire choice. -/
theorem fiberHalfBits_surjective :
    Function.Surjective (fiberHalfBits L N ports hn nl slots next v) := by
  classical
  intro packed
  obtain ⟨given, pack⟩ := (compact).pack_surjective packed
  let ActivePre := {u : Pre // next.owns v (restored u)}
  let ActivePost := {u : Post // next.owns v u}
  let sites : ActivePre ≃ ActivePost := (restored).subtypeEquivOfSubtype
  let activeWidth (u : ActivePre) (side : Side) :
      (compact).width (u.val, side) = N.width (L.halfArc u.val side) :=
    ite_eq_left u.property
  let decoded (u : ActivePre) (side : Side) : BitString (N.width (L.halfArc u.val side)) :=
    fun b => given (u.val, side) (Fin.cast (activeWidth u side).symm b)
  let zero (u : Pre) : hiddenAt (restored u) := ⟨fun _ _ => false, fun _ _ => false⟩
  let outWidth (u : Pre) (k : Fin (2 ^ p)) :=
    congrArg Sigma.fst (original_departure u k (zero u))
  let inWidth (u : Pre) (k : Fin (2 ^ p)) :=
    congrArg Sigma.fst (original_arrival u k (zero u))
  let localChoice (u : ActivePre) : hiddenAt (sites u).val :=
    ⟨fun k => cast (congrArg BitString (outWidth u.val k)) (decoded u (.inl k)),
      fun k => cast (congrArg BitString (inWidth u.val k)) (decoded u (.inr k))⟩
  let choice : FiberHalfChoice L N ports hn nl slots next v :=
    Equiv.piCongrLeft (fun s : ActivePost => hiddenAt s.val) sites localChoice
  have recovered (u : ActivePre) (side : Side) :
      originalArguments L N hn nl slots (restored u.val) (choice (sites u))
        (L.halfArc u.val side) = decoded u side := by
    have atSite : choice (sites u) = localChoice u := Equiv.piCongrLeft_apply_apply _ _ _ _
    rw [atSite]
    cases side with
    | inl k =>
      have typed : (⟨_, (localChoice u).1 k⟩ : PreparedWord) = ⟨_, decoded u (.inl k)⟩ :=
        Sigma.ext (outWidth u.val k).symm (cast_heq _ _)
      exact eq_of_heq (Sigma.mk.inj ((original_departure u.val k (localChoice u)).trans typed)).2
    | inr k =>
      have typed : (⟨_, (localChoice u).2 k⟩ : PreparedWord) = ⟨_, decoded u (.inr k)⟩ :=
        Sigma.ext (inWidth u.val k).symm (cast_heq _ _)
      exact eq_of_heq (Sigma.mk.inj ((original_arrival u.val k (localChoice u)).trans typed)).2
  refine ⟨choice, ?_⟩
  unfold fiberHalfBits
  rw [← pack]
  apply congrArg (compact).pack
  funext q b
  obtain ⟨u, side⟩ := q
  by_cases live : next.owns v (restored u)
  · let site : ActivePre := ⟨u, live⟩
    simp only [RestrictedGuess.word, fiberHalfArgument, dite_eq_left live]
    change originalArguments L N hn nl slots (restored u) (choice (sites site))
      (L.halfArc u side) (Fin.cast (activeWidth site side) b) = given (u, side) b
    exact (congrFun (recovered site side) _).trans
      (congrArg (given (u, side)) (Fin.ext rfl))
  · have empty : (compact).width (u, side) = 0 := ite_eq_right live
    exact Fin.elim0 (Fin.cast empty b)

local notation "count" => (n * 2 ^ (p + r)) * (2 ^ p + 2 ^ p)

open Classical in
/-- Expand the charged refresh bits and produce the complete site-major pointer table before
any shrinking gather needs the child arguments. Both write regions have an exact frame. -/
theorem expand_half_choices {w raw payload pointers U : ℕ}
    (T : NativePreparedMaskedChoice.Tables) (mem : ℕ → ℕ)
    (widthAt : ∀ i : Fin count, mem (T.widths + i.val) = (halves).lengths i)
    (flagAt : ∀ i : Fin count,
      mem (T.flags + i.val) = (decide (active ((halves).order.symm i))).toNat)
    (widthBefore : T.widths + count ≤ payload) (flagsBefore : T.flags + count ≤ payload)
    (rawBefore : raw + (compact).extent ≤ payload)
    (payloadBefore : payload + (halves).extent ≤ pointers)
    (room : Fits w (pointers + count)) (one : Fits w 1)
    (bound : ∀ i : Fin count, (halves).lengths i ≤ U)
    (rawImage : ChoiceTapeAt (fiberHalfBits L N ports hn nl slots next v choice) raw mem) :
    let expand := NativePreparedMaskedChoice.initial T raw payload count (halves).extent mem
    let offsets := NativePreparedOffsets.initialAt T.widths pointers count payload mem
    ∃ y, ExecWithin w (followedBy NativePreparedMaskedChoice.code NativePreparedOffsets.code)
        (banks expand offsets.regs) y
        (((9 * (halves).extent + 2) + (count * (7 * U + 16) + 2)) + (8 * count + 2)) ∧
      (∀ u : Pre, Source N u (argument u)
        (pointers + (positionNumber n (p + r) u).val * (2 ^ p + 2 ^ p)) pointers y.mem) ∧
      (∀ i : Fin count, payload ≤ y.mem (pointers + i.val)) ∧
      ∀ b, (b < payload ∨ payload + (halves).extent ≤ b) →
        (b < pointers ∨ pointers + count ≤ b) → y.mem b = mem b := by
  intro expand offsets
  have payloadFit : Fits w (payload + (halves).extent) :=
    room.of_le (payloadBefore.trans (Nat.le_add_right ..))
  obtain ⟨full, copy, packed, kept⟩ := NativePreparedMaskedChoice.exec halves active T mem words
    widthAt flagAt widthBefore flagsBefore rawBefore payloadFit (room.of_le (Nat.le_add_left ..))
    one bound rawImage (by intro q b off; simp only [fiberHalfArgument, dite_eq_right off])
  have widths (i : Fin count) : full.mem (T.widths + i.val) = (halves).lengths i :=
    (kept _ (.inl ((Nat.add_lt_add_left i.isLt _).trans_le widthBefore))).trans (widthAt i)
  obtain ⟨after, scan, _, ptr, frame⟩ := NativePreparedOffsets.execAt halves T.widths pointers
    payload full.mem widths (widthBefore.trans ((Nat.le_add_right ..).trans payloadBefore))
    room payloadFit
  obtain ⟨y, run, memory⟩ := followedBy_exec copy scan
  refine ⟨y, run, ?_, ?_, fun b a c => (congrFun memory b).trans ((frame _ c).trans (kept _ a))⟩
  swap
  · intro i
    rw [memory, ptr]
    exact Nat.le_add_right ..
  intro u
  rw [memory]
  apply source_of_halfChoice L N ports hn nl slots next v choice u after.mem (payload := payload)
  · intro bit
    exact (frame _ (.inl ((Nat.add_lt_add_left bit.isLt _).trans_le payloadBefore))).trans
      (packed bit)
  · intro q
    rw [ptr, FieldTape.slice_start]
    rfl
  · exact payloadBefore

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
