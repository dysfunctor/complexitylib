/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedNativeTapeFields
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRefresh
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefresh
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkNumbering
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefreshNumbering
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryOriginalPortRecords
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexPlacement
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshNetworkFields

/-!
# The refresh handoff for oriented original child half-edges

A refresh's original callback reads its separate outgoing and incoming fields.
The numbered child incidence recovers exactly the existing prepared half-port key.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Geometry SixPartyLayout PortRefresh RotationMap

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}

local notation "P" => plan L N
local notation "Old" => Arc n (2 ^ p) (p + r)
local notation "Restored" => NumberedPosition (n * 2 ^ p) r
local notation "num" => input L
local notation "outNum" => output L ports hn nl slots

omit [Field K] in
private theorem departure_value
    (a : ((Fin n × BitString r) × Fin (2 ^ p)) × Fin (2 ^ p))
    (v : (Fin n × BitString r) × Fin (2 ^ p)) (h : (P).Half v)
    (hit : oldSite a = v) :
    letI := Classical.decEq (Fin n × BitString r)
    (⟨(P).width a.fst a.snd, (P).oldAssignment v h a⟩ : PreparedWord) =
      ⟨_, h.fst (Prod.snd a.fst)⟩ := by
  subst v
  obtain ⟨⟨x, k⟩, port⟩ := a
  simp only [BundlePlan.oldAssignment, dite_true]

omit [Field K] in
private theorem arrival_value
    (a : ((Fin n × BitString r) × Fin (2 ^ p)) × Fin (2 ^ p))
    (v : (Fin n × BitString r) × Fin (2 ^ p)) (h : (P).Half v)
    (hit : oldTarget (P).base (P).arrival a = v) (noLoop : v ≠ oldSite a) :
    letI := Classical.decEq (Fin n × BitString r)
    (⟨(P).width a.fst a.snd, (P).oldAssignment v h a⟩ : PreparedWord) =
      ⟨_, h.snd ((P).base a.fst).snd⟩ := by
  subst v
  obtain ⟨⟨x, k⟩, port⟩ := a
  let e := (x, k)
  simp only [BundlePlan.oldAssignment, dite_eq_right noLoop, dite_true]
  have old : ((P).base).symm (((P).base e).fst, ((P).base e).snd) = e :=
    ((P).base).symm_apply_apply e
  apply Sigma.ext
  · change (P).width e port = (P).width _ _
    rw [old, Equiv.symm_apply_apply]
  · exact (cast_heq _ _).trans (cast_heq _ _)

omit [Field K] in
private theorem numbered_argument (v : Restored)
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) v) (e : Old) :
    letI := Classical.decEq (Fin n × BitString r)
    (⟨N.width e, originalArguments L N hn nl slots v h e⟩ : PreparedWord) =
      ⟨((num).network N).width ((num).edges e),
        (P).oldAssignment ((outNum).nodes.symm v) h ((num).edges e)⟩ := by
  let _ : DecidableEq (Fin n × BitString r) := Classical.decEq _
  let transported (b) : BitString (N.width ((num).edges.symm b)) :=
    (P).oldAssignment ((outNum).nodes.symm v) h b
  change (⟨N.width e, (Equiv.piCongrLeft' (fun a => BitString (N.width a)) (num).edges).symm
    transported e⟩ : PreparedWord) =
      ⟨N.width ((num).edges.symm ((num).edges e)), transported ((num).edges e)⟩
  rw [Equiv.piCongrLeft'_symm_apply]
  exact ShrinkVertexStep.transport_packedWord N.width ((num).edges.symm_apply_apply e) _

private theorem input_site (u : NumberedPosition n (p + r)) :
    (outNum).nodes.symm (vertices L ports hn nl slots u) = (num).nodes u := by
  rw [vertices, Equiv.trans_apply, Equiv.symm_apply_apply]

omit [Field K] in
private theorem routed_slot (a : Old) :
    ((P).base ((num).edges a).fst).snd = Prod.snd (L.route a).fst := by
  rcases a with ⟨⟨x, k⟩, lane⟩
  rfl

omit [Field K] in
/-- The original outgoing child incidence reads the outgoing word of its restored port. -/
theorem original_departure (u : NumberedPosition n (p + r)) (k : Fin (2 ^ p))
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots)
      (vertices L ports hn nl slots u)) :
    let e := L.halfArc u (Sum.inl k)
    (⟨N.width e, originalArguments L N hn nl slots (vertices L ports hn nl slots u) h e⟩ :
        PreparedWord) = ⟨_, h.fst k⟩ := by
  intro e
  have hit : oldSite ((num).edges e) = (outNum).nodes.symm (vertices L ports hn nl slots u) :=
    ((num).source_eq e).trans (input_site u).symm
  exact (numbered_argument (vertices L ports hn nl slots u) h e).trans
    (departure_value ((num).edges e) _ h hit)

omit [Field K] in
/-- The original incoming child incidence reads the independently chosen incoming word. -/
theorem original_arrival (u : NumberedPosition n (p + r)) (k : Fin (2 ^ p))
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots)
      (vertices L ports hn nl slots u)) :
    let e := L.halfArc u (Sum.inr k)
    (⟨N.width e, originalArguments L N hn nl slots (vertices L ports hn nl slots u) h e⟩ :
        PreparedWord) = ⟨_, h.snd k⟩ := by
  intro e
  let v := vertices L ports hn nl slots u
  let dart : Old := ((u.fst, k), u.snd)
  have arrives : L.route e = dart := L.route.apply_symm_apply dart
  have dest : site (L.route e) = u := congrArg site arrives
  have target : oldTarget (P).base (P).arrival ((num).edges e) = (outNum).nodes.symm v :=
    ((num).target_eq e).trans ((congrArg (num).nodes dest).trans (input_site u).symm)
  have noLoop : (outNum).nodes.symm v ≠ oldSite ((num).edges e) := by
    intro eq
    have oldEq : u = site e := (num).nodes.injective
      ((input_site u).symm.trans (eq.trans ((num).source_eq e)))
    have wrong : (L.base e.fst).fst = Prod.fst e.fst :=
      (congrArg Prod.fst dest).trans (congrArg Prod.fst oldEq)
    exact L.loopless e.fst wrong
  have slot : ((P).base ((num).edges e).fst).snd = k :=
    (routed_slot e).trans (congrArg (fun e : Old => Prod.snd e.fst) arrives)
  have word := arrival_value ((num).edges e) _ h target noLoop
  rw [slot] at word
  exact (numbered_argument v h e).trans word

variable [Fintype D] [DecidableEq D]

/-- A selected numbered refresh presents its original independent half-edge values at the
same prepared keys consumed by the addressed history evaluator. -/
noncomputable def originalPortRecords
    (term : (P).PortTerm (G := ports) (K := K)) :
    OriginalPortRecords
      (records := ⟨fun v => Records (ports := ports) (pad := pad) v, fun _ => inferInstance⟩)
      (preparedTerm (hn := hn) (nl := nl) (slots := slots) term) where
  key _ _ i := i.elim (.half 0) (.half 1)
  read_at v h bits u i := by
    obtain ⟨u, rfl⟩ := u
    cases i with
    | inl k =>
      change some (⟨_, h.fst k⟩ : PreparedWord) = _
      exact congrArg some (original_departure u k h).symm
    | inr k =>
      change some (⟨_, h.snd k⟩ : PreparedWord) = _
      exact congrArg some (original_arrival u k h).symm

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering


namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.OriginalPortRecords

variable {n degree lanes : ℕ} {K W E : Type} [CommSemiring K]
  {A : Level n degree lanes} {N : A.Network K}
  {src dst : E → W} {M : WidthNetwork src dst K}
  {place : NumberedPosition n lanes → W} {records : RecordFamily W}
  {eval : PreparedContraction N M place records.Address}

/-- The actual native tape of either a shrinking or a refresh callback supplies each
preceding child half-edge at the corresponding lifted prepared key. -/
theorem gathered_half (ports : OriginalPortRecords eval) (v : W) (h : eval.Hidden v)
    (args : (e : E) → BitString (M.width e))
    (u : {u // place u = v}) (slot : Fin degree ⊕ Fin degree) {count : ℕ}
    (order : records.Address v ≃ Fin count) (mem : ℕ → ℕ)
    (reads : ∀ (key : records.Address v)
      (i : Fin ((eval.sourceLayout v h args order).width key)),
      mem (eval.gatheredAddress v h args order key + i.val) =
        (eval.sourceWords v h args order key i).toNat) :
    ∀ i : Fin (N.width (A.halfArc u.val slot)),
      mem (eval.gatheredAddress v h args order (ports.key v u slot) + i.val) =
        (eval.oldAssignment v h args u (A.halfArc u.val slot) i).toNat :=
  eval.gatheredWord_of_prepare v h args order (ports.key v u slot)
    (eval.oldAssignment v h args u (A.halfArc u.val slot)) (ports.read_at v h args u slot)
    mem (reads _)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.OriginalPortRecords
