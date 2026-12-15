/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSiteTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshOriginalPorts
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildSiteTape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshOriginalPorts
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefresh
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryNetworkRefreshNumbering
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRefresh
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedNativeTapeFields
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshNetworkFields

/-!
# Feed a child site tape from the actual refresh readback

At a block boundary the next refresh reads separate old departure and arrival
fields. The site-specific tape follows those existing prepared record keys.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open WordRAM PortRefresh RotationMap Geometry SixPartyLayout NativeMotifInput
open ShrinkVertexStep ShrinkVertexStep.NativeChildSiteTape

variable {K D : Type} [Field K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}

local notation "Degree" => 2 ^ p
local notation "HalfCount" => Degree + Degree
local notation "Lanes" => p + r
local notation "Old" => Arc n Degree Lanes
local notation "restored" => vertices L ports hn nl slots

omit [Field K] in
/-- The actual refresh old callback is zero on arcs absent from the original site. -/
theorem original_offsite (u : NumberedPosition n Lanes)
    (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots) (restored u))
    (a : Old) (off : ∀ i : Fin HalfCount, incidence L u i ≠ a) (b : Fin (N.width a)) :
    originalArguments L N hn nl slots (restored u) h a b = false := by
  let _ : DecidableEq (Fin n × BitString r) := Classical.decEq _
  let P := plan L N
  let oldNumbering := input L
  let v := (output L ports hn nl slots).nodes.symm (restored u)
  have atSite : v = oldNumbering.nodes u := input_site u
  have apart := nonincident_endpoints L u a off
  have dep : v ≠ oldSite (oldNumbering.edges a) :=
    fun eq => apart.1 (oldNumbering.nodes.injective
      ((oldNumbering.source_eq a).symm.trans (eq.symm.trans atSite)))
  have arr : v ≠ oldTarget P.base P.arrival (oldNumbering.edges a) :=
    fun eq => apart.2 (oldNumbering.nodes.injective
      ((oldNumbering.target_eq a).symm.trans (eq.symm.trans atSite)))
  let allZero (x : PreparedWord) := ∀ i : Fin x.fst, x.snd i = false
  have zeros : allZero ⟨(oldNumbering.network N).width (oldNumbering.edges a),
      P.oldAssignment v h (oldNumbering.edges a)⟩ := by
    intro i
    change P.oldAssignment v h (oldNumbering.edges a) i = false
    rw [BundlePlan.oldAssignment, dite_eq_right dep, dite_eq_right arr]
  exact ((numbered_argument (restored u) h a).symm ▸ zeros :
    allZero ⟨_, originalArguments L N hn nl slots (restored u) h a⟩) b

variable [Fintype D] [DecidableEq D]
  (term : (plan L N).PortTerm (G := ports) (K := K))
  (u : NumberedPosition n (p + r))
  (h : HiddenArguments (N := N) (hn := hn) (nl := nl) (slots := slots)
    (vertices L ports hn nl slots u))
  (bits : (a : Arc (n * 2 ^ p) d₀ r) → BitString ((termNetwork L N hn nl slots term).width a))
  {count : ℕ}
  (order : Records (ports := ports) (pad := pad) (vertices L ports hn nl slots u) ≃ Fin count)

local notation "eval" => preparedTerm (hn := hn) (nl := nl) (slots := slots) term
local notation "site" => restored u
local notation "owner" => (Subtype.mk u rfl : {x // restored x = site})
local notation "fields" => PreparedContraction.sourceLayout (eval) site h bits order
local notation "original" => originalArguments L N hn nl slots site h
local notation "keys" =>
  OriginalPortRecords.key (originalPortRecords (hn := hn) (nl := nl) (slots := slots) term)
    site owner

/-- The pointer is the actual gathered address of the refresh's chosen oriented half-wire. -/
noncomputable def childSitePointer (i : Fin HalfCount) : ℕ :=
  (eval).gatheredAddress site h bits order (keys (finSumFinEquiv.symm i))

omit [DecidableEq D] in
/-- The refresh's addressed half-words supply the exact earlier local child input, with
the gathered span bounding every pointer read. -/
theorem child_site_source {halfBase limit : ℕ} (mem : ℕ → ℕ)
    (reads : ∀ (key : Records (ports := ports) (pad := pad) site) (b : Fin ((fields).width key)),
      mem ((eval).gatheredAddress site h bits order key + b.val) =
        ((eval).sourceWords site h bits order key b).toNat)
    (pointers : ∀ i : Fin HalfCount, mem (halfBase + i.val) =
      childSitePointer term u h bits order i)
    (before : (eval).gatherEnd site h bits order ≤ limit) :
    Source N u original halfBase limit mem := by
  classical
  refine ⟨?_, ?_, original_offsite u h⟩
  · intro i
    let s := finSumFinEquiv.symm i
    let key := keys s
    have present := (originalPortRecords (hn := hn) (nl := nl) (slots := slots) term).read_at
      site h bits owner s
    have width : (fields).width key = N.width (incidence L u i) :=
      (eval).sourceWidth_of_prepare site h bits order key (original (incidence L u i)) present
    rw [pointers, childSitePointer, ← width]
    exact ((eval).gatheredAddress_end site h bits order key).trans before
  · intro i b
    rw [pointers, childSitePointer]
    exact (originalPortRecords (hn := hn) (nl := nl) (slots := slots) term).gathered_half
      site h bits owner (finSumFinEquiv.symm i) order mem reads b

omit [DecidableEq D] in
/-- Feed the preceding launcher using the refresh's actual gathered half-word readback.
The native tape pass charges every visited arc, row and copied bit. -/
theorem child_site_exec {w halfBase rows base : ℕ}
    (T : NativePreparedChildVisits.Tables) (mem : ℕ → ℕ)
    (below : Below (n := n) (d := Degree) (r := Lanes) T halfBase rows base)
    (reads : ∀ (key : Records (ports := ports) (pad := pad) site) (b : Fin ((fields).width key)),
      mem ((eval).gatheredAddress site h bits order key + b.val) =
        ((eval).sourceWords site h bits order key b).toNat)
    (pointers : ∀ i : Fin HalfCount, mem (halfBase + i.val) =
      childSitePointer term u h bits order i)
    (before : (eval).gatherEnd site h bits order ≤ T.raw)
    (routes : ∀ e, mem (T.inverse + (arcNumber n Degree Lanes e).val) =
      (arcNumber n Degree Lanes (L.route.symm e)).val)
    (widths : ∀ e, mem (T.widths + (arcNumber n Degree Lanes e).val) = N.width e)
    (room : Fits w (base + (tape N).extent)) (one : Fits w 1) :
    ∃ y, ExecWithin w code (initial N u T halfBase rows base mem) y (ticks N u) ∧
      ChoiceTapeAt ((tape N).pack original) base y.mem ∧
      ∀ a < T.raw, y.mem a = mem a :=
  exec N u T original mem below
    (child_site_source term u h bits order mem reads pointers before) routes widths room one

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
