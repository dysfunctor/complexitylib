/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshHalfChoice
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRefresh
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinarySelectedFiberCharge

/-! # Chronological hidden choices of an appended contraction -/

public section


namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace PreparedContraction

variable {V E W F U H K : Type} [Finite V] [Finite W] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W} {src'' dst'' : H → U}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
  {T : WidthNetwork src'' dst'' K} {first : V → W} {last : W → U}
  {A : W → Type} {B : U → Type}
  (a : PreparedContraction N M first A) (b : PreparedContraction M T last B)
  (embed : ∀ v (u : {z // last z = v}), A u.val → B v)
  (decode : ∀ v, B v → Option ((u : {z // last z = v}) × A u.val))
  (owned : U → Prop)

local notation "Later" => {v : U // owned v}
local notation "Earlier" => {u : W // owned (last u)}
local notation "Joined" => (a.append b embed decode)

/-- Reindex the hidden choices of an appended evaluator by its actual contributing sites.
Each earlier site uses the unique later site given by the evaluator's placement function. -/
@[expose] def ownedAppendEquiv :
    ((v : Later) → (Joined).Hidden v.val) ≃
      (((u : Earlier) → a.Hidden u.val) × ((v : Later) → b.Hidden v.val)) where
  toFun h := (fun u => (h ⟨last u.val, u.property⟩).2 ⟨u.val, rfl⟩, fun v => (h v).1)
  invFun h v := (h.2 v, fun u => h.1 ⟨u.val, (congrArg owned u.property).mpr v.property⟩)
  left_inv h := by
    funext v
    apply Prod.ext
    · rfl
    funext u
    obtain ⟨v, hv⟩ := v
    obtain ⟨u, hu⟩ := u
    dsimp only at hu
    subst v
    rfl
  right_inv _ := rfl

/-- The inverse feeds the same earlier hidden word and the actual later old arguments
to each original factor. -/
theorem ownedAppendEquiv_oldAssignment
    (h : ((u : Earlier) → a.Hidden u.val) × ((v : Later) → b.Hidden v.val))
    (v : Later) (bits : (e : H) → BitString (T.width e))
    (u : {u : V // (last ∘ first) u = v.val}) :
    (Joined).oldAssignment v.val ((ownedAppendEquiv a b embed decode owned).symm h v) bits u =
      let mid := composeFiber first last v.val u
      a.oldAssignment mid.1.val
        (h.1 ⟨mid.1.val, (congrArg owned mid.1.property).mpr v.property⟩)
        (b.oldAssignment v.val (h.2 v) bits mid.1) mid.2 :=
  rfl

/-- The earlier occurrence selects exactly the same base parameters after reindexing. -/
theorem ownedAppendEquiv_selectEarlier
    (h : ((u : Earlier) → a.Hidden u.val) × ((v : Later) → b.Hidden v.val))
    (v : Later) (bits : (e : H) → BitString (T.width e))
    (u : {u : W // last u = v.val}) (m : a.Map u.val) :
    (Joined).selectParameters v.val ((ownedAppendEquiv a b embed decode owned).symm h v) bits
        (.inr ⟨u, m⟩) =
      a.selectParameters u.val (h.1 ⟨u.val, (congrArg owned u.property).mpr v.property⟩)
        (b.oldAssignment v.val (h.2 v) bits u) m :=
  rfl

/-- The later occurrence selects exactly the same base parameters after reindexing. -/
theorem ownedAppendEquiv_selectLater
    (h : ((u : Earlier) → a.Hidden u.val) × ((v : Later) → b.Hidden v.val))
    (v : Later) (bits : (e : H) → BitString (T.width e)) (m : b.Map v.val) :
    (Joined).selectParameters v.val ((ownedAppendEquiv a b embed decode owned).symm h v) bits
        (.inl m) =
      b.selectParameters v.val (h.2 v) bits m :=
  rfl

end PreparedContraction

namespace BinaryLane.NativeOwnerSchedule

open Geometry SixPartyLayout ShrinkVertexStep PortRefresh RotationMap RefreshNumbering
open PartyTensor

section ShrinkRefresh

variable {K D : Type} [Field K] {n j p r d pad final : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j (p + r))}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ p) (p + r)}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ p)
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
  (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d)
  (tail : Path (((n * 2 ^ tagBits (2 ^ j)) * 2 ^ p) * 2 ^ r) final)
  (terminal : Fin final)

local notation "M" => step.outputNumbering.network term.network
local notation "LaterPath" => (Path.cons (Step.refresh B ports hn nl slots) tail)

/-- The native refresh suffix tests membership using the restored vertex. -/
theorem refresh_owns_iff (u : NumberedPosition (n * 2 ^ tagBits (2 ^ j)) (p + r)) :
    tail.owns terminal (vertices B ports hn nl slots u) ↔ (LaterPath).owns terminal u := by
  change tail.owner (positionNumber _ _ (vertices B ports hn nl slots u)) = terminal ↔
    tail.owner (positionNumber _ _
      (vertices B ports hn nl slots ((positionNumber _ _).symm (positionNumber _ _ u)))) = terminal
  rw [Equiv.symm_apply_apply]

variable (refresh : (RefreshNumbering.plan (K := K) (p := p) (r := r) B
  (step.outputNumbering.network term.network)).PortTerm (G := ports) (K := K))

local notation "Shrink" => step.preparedTerm N term S grid
local notation "Refresh" => RefreshNumbering.preparedTerm (L := B) (N := M)
  (ports := ports) (hn := hn) (nl := nl) (slots := slots) refresh

variable (embed : ∀ v (u : {z // vertices B ports hn nl slots z = v}),
    step.Records u.val → RefreshNumbering.Records (ports := ports) (pad := pad) v)
  (decode : ∀ v, RefreshNumbering.Records (ports := ports) (pad := pad) v →
    Option ((u : {z // vertices B ports hn nl slots z = v}) × step.Records u.val))

/-- A real shrinking visit immediately before its retained refresh has precisely the
two chronological paid hidden choices over its actual continuation. -/
@[expose] noncomputable def shrinkRefreshHiddenEquiv :
    ((v : {v // tail.owns terminal v}) → ((Shrink).append Refresh embed decode).Hidden v.val) ≃
      (step.FiberChoice N term ((LaterPath).owns terminal) ×
        FiberHalfChoice B M ports hn nl slots tail terminal) := by
  exact (PreparedContraction.ownedAppendEquiv Shrink Refresh embed decode
      (tail.owns terminal)).trans
    ((Equiv.piCongrLeft (fun u => step.PreparedHidden N term u.val)
      (Equiv.subtypeEquivRight (refresh_owns_iff ports hn nl slots tail terminal))).prodCongr
      (Equiv.refl _))


/-- The fully typed inverse sends the retained refresh word to its exact site. -/
theorem shrinkRefreshHiddenEquiv_refresh
    (paid : step.FiberChoice N term ((LaterPath).owns terminal) ×
      FiberHalfChoice B M ports hn nl slots tail terminal)
    (v : {v // tail.owns terminal v}) :
    (((shrinkRefreshHiddenEquiv step N term S grid ports hn nl slots tail terminal
      refresh embed decode).symm paid v).1) = paid.2 v :=
  rfl

/-- The same inverse sends a typed shrinking word to the original predecessor site. -/
theorem shrinkRefreshHiddenEquiv_shrink
    (paid : step.FiberChoice N term ((LaterPath).owns terminal) ×
      FiberHalfChoice B M ports hn nl slots tail terminal)
    (v : {v // tail.owns terminal v}) (u : {u // vertices B ports hn nl slots u = v.val}) :
    (((shrinkRefreshHiddenEquiv step N term S grid ports hn nl slots tail terminal
      refresh embed decode).symm paid v).2 u) =
      paid.1 ⟨u.val, (refresh_owns_iff ports hn nl slots tail terminal u.val).mp
        ((congrArg (tail.owns terminal) u.property).mpr v.property)⟩ :=
  rfl


end ShrinkRefresh

section ShrinkStep

open ShrinkVertexStep.NativePreparedOwnerMasks

variable {K V E : Type} [Field K] [Finite V]
  {n j r out final : ℕ} {src dst : E → V} {orig : WidthNetwork src dst K}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  {first : V → NumberedPosition n (shrinkBits j r)}
  {keys : NumberedPosition n (shrinkBits j r) → Type}
  {N : A.Network K} (prior : PreparedContraction orig N first keys)
  (step : ShrinkVertexStep A B)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)
  (rows : ℕ) (tail : Path ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ r) final) (terminal : Fin final)

local notation "BeforePath" => (Path.cons (Step.shrink step rows) tail)
local notation "Here" => step.preparedTerm N term S grid

/-- The physical shrink owner table selects the same preceding positions as the contraction. -/
theorem shrink_owns_iff (u : NumberedPosition n (shrinkBits j r)) :
    tail.owns terminal (step.place u) ↔ (BeforePath).owns terminal u := by
  change tail.owner (positionNumber _ _ (step.place u)) = terminal ↔
    tail.owner (step.ownerKey (positionNumber _ _ u)) = terminal
  unfold ShrinkVertexStep.ownerKey
  rw [Equiv.symm_apply_apply]

variable (embed : ∀ v (u : {z // step.place z = v}), keys u.val → step.Records v)
  (decode : ∀ v, step.Records v → Option ((u : {z // step.place z = v}) × keys u.val))

/-- Appending the next actual weighted shrinking term appends exactly its native charged
fiber. The earlier recursive choices are restricted by the real checked predecessor path. -/
@[expose] noncomputable def appendShrinkHiddenEquiv :
    ((v : {v // tail.owns terminal v}) → (prior.append Here embed decode).Hidden v.val) ≃
      (((u : {u // (BeforePath).owns terminal u}) → prior.Hidden u.val) ×
        step.FiberChoice N term (tail.owns terminal)) := by
  exact (PreparedContraction.ownedAppendEquiv prior Here embed decode
      (tail.owns terminal)).trans
    ((Equiv.piCongrLeft (fun u => prior.Hidden u.val)
      (Equiv.subtypeEquivRight (shrink_owns_iff step rows tail terminal))).prodCongr
      (Equiv.refl _))

/-- The earlier prefix receives the real child argument of the appended shrinking evaluator. -/
theorem appendShrinkHiddenEquiv_oldAssignment
    (paid : ((u : {u // (BeforePath).owns terminal u}) → prior.Hidden u.val) ×
      step.FiberChoice N term (tail.owns terminal))
    (v : {v // tail.owns terminal v})
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (u : {u : V // (step.place ∘ first) u = v.val}) :
    (prior.append Here embed decode).oldAssignment v.val
        ((appendShrinkHiddenEquiv prior step term S grid rows tail terminal
          embed decode).symm paid v) bits u =
      let mid := PreparedContraction.composeFiber first step.place v.val u
      prior.oldAssignment mid.1.val
        (paid.1 ⟨mid.1.val, (shrink_owns_iff step rows tail terminal mid.1.val).mp
          ((congrArg (tail.owns terminal) mid.1.property).mpr v.property)⟩)
        ((Here).oldAssignment v.val (paid.2 v) bits mid.1) mid.2 :=
  rfl

/-- The newly appended shrinking occurrence reads its selected native fiber without a cast. -/
theorem appendShrinkHiddenEquiv_selectHere
    (paid : ((u : {u // (BeforePath).owns terminal u}) → prior.Hidden u.val) ×
      step.FiberChoice N term (tail.owns terminal))
    (v : {v // tail.owns terminal v})
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (m : (Here).Map v.val) :
    (prior.append Here embed decode).selectParameters v.val
        ((appendShrinkHiddenEquiv prior step term S grid rows tail terminal
          embed decode).symm paid v) bits (.inl m) =
      (Here).selectParameters v.val (paid.2 v) bits m :=
  rfl

/-- The earlier map keeps its original hidden word and the child arguments from the new term. -/
theorem appendShrinkHiddenEquiv_selectEarlier
    (paid : ((u : {u // (BeforePath).owns terminal u}) → prior.Hidden u.val) ×
      step.FiberChoice N term (tail.owns terminal))
    (v : {v // tail.owns terminal v})
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (u : {u // step.place u = v.val}) (m : prior.Map u.val) :
    (prior.append Here embed decode).selectParameters v.val
        ((appendShrinkHiddenEquiv prior step term S grid rows tail terminal
          embed decode).symm paid v) bits (.inr ⟨u, m⟩) =
      prior.selectParameters u.val
        (paid.1 ⟨u.val, (shrink_owns_iff step rows tail terminal u.val).mp
          ((congrArg (tail.owns terminal) u.property).mpr v.property)⟩)
        ((Here).oldAssignment v.val (paid.2 v) bits u) m :=
  rfl

end ShrinkStep


end BinaryLane.NativeOwnerSchedule
end Cslib.Circuits.Frontier.ShrinkPacking
