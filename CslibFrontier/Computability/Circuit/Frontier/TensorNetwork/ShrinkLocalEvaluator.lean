/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.VariableWidthNetwork

/-!
# Evaluating a packed tensor from its local assignments

At a fixed position, enumerate the half-wires of the relocated tensors and the
private supply fields of the assigned motif sites. A summand reads one original
factor per relocated vertex and one actual table entry per assigned party.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open Finset

/-- Sum over the old and private words, multiplying each of the two addressed
families of factors exactly once for those words. -/
def contractLocalFactors {A Y U M R : Type} [Fintype A] [Fintype Y] [Fintype U] [Fintype M]
    [CommSemiring R] (old : A → Y → U → R) (maps : A → Y → M → R) : R :=
  ∑ a, ∑ y, (∏ u, old a y u) * ∏ m, maps a y m

/-- Equal values at every address give the same local contraction. -/
theorem contractLocalFactors_congr {A Y U M R : Type}
    [Fintype A] [Fintype Y] [Fintype U] [Fintype M] [CommSemiring R]
    {old old' : A → Y → U → R} {maps maps' : A → Y → M → R}
    (ha : ∀ a y u, old a y u = old' a y u) (hm : ∀ a y m, maps a y m = maps' a y m) :
    contractLocalFactors old maps = contractLocalFactors old' maps' :=
  sum_congr rfl fun a _ => sum_congr rfl fun y _ => congrArg₂ (· * ·)
    (prod_congr rfl fun u _ => ha a y u) (prod_congr rfl fun m _ => hm a y m)

end Cslib.Circuits.Frontier.ShrinkPacking

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open SixPartyLayout Finset

variable {X T L : Type} {d : ℕ} (G : Geometry X T L d) [AddGroup T]
    {first : Bool} {out : ℕ}

/-- The motif sites whose local contractions take place at this packed position. -/
abbrev LocalSite (first : Bool) (v : Position X T L) :=
  {a : G.Motif × Site // G.roleSite first a.1 a.2 = v}

/-- One party-map occurrence of a motif site owned by the position. -/
abbrev LocalMap (first : Bool) (v : Position X T L) :=
  (a : G.LocalSite first v) × {p : Party // site first p = a.val.2}

/-- All private supply strings summed within this packed position. -/
abbrev LocalPrivateFields (first : Bool) (w : G.Motif → Supply → ℕ) (v : Position X T L) :=
  (a : G.LocalSite first v) → (e : Private first a.val.2) → BitString (w a.val.1 e.val)

namespace LocalMap

variable {G} {v : Position X T L}

/-- The motif whose admitted grid entry is evaluated. -/
def motif : G.LocalMap first v → G.Motif
  | ⟨⟨(m, _), _⟩, _⟩ => m

/-- The party whose input tuple is read from the selected motif. -/
def party : G.LocalMap first v → Party
  | ⟨_, ⟨p, _⟩⟩ => p

/-- The map belongs to this position under its actual party placement. -/
theorem roleSite_eq (m : G.LocalMap first v) :
    G.roleSite first m.motif (site first m.party) = v := by
  obtain ⟨⟨⟨motif, s⟩, hs⟩, ⟨p, hp⟩⟩ := m
  exact hp.symm ▸ hs

end LocalMap

variable [DecidableEq X] [DecidableEq T] [DecidableEq L]
  (width : G.Motif → Supply → ℕ) (pos : ∀ e : Shared first, 0 < keptCount d out first e)
  (next : Equiv.Perm T) (v : Position X T L)
  (z : (a : G.IncidentSlots (first := first) (out := out) next v) →
    BitString (G.paddedWidth width a.val))

/-- Read the precise supply tuple for the addressed party map. Shared strings
are reassembled from the incident slots. Private ones come from the local sum. -/
def localMapInput (privateBits : G.LocalPrivateFields first width v)
    (m : G.LocalMap first v) : SourceFields (width m.motif) m.party :=
  let allBits (a : G.PaddedSlot first out) : BitString (G.paddedWidth width a) :=
    if h : G.paddedEnd next first true a = v ∨ G.paddedEnd next first false a = v then
      z ⟨a, h⟩
    else fun _ => false
  let shared := (G.sharedSlotEquiv width pos).symm allBits
  match m with
  | ⟨a, ⟨p, hp⟩⟩ =>
    readFields first (width a.val.1) p hp (shared a.val.1) (privateBits a)

variable [Fintype X] [Fintype T] [Fintype L] {R : Type} [CommSemiring R]

open scoped Classical in
/-- Expand the actual local supply contraction into one private assignment and
one factor per addressed party map. -/
theorem localTable_eq_localMaps
    (F : (m : G.Motif) → (p : Party) → SourceFields (width m) p → R) :
    G.localTable width pos next F v z =
      ∑ y : G.LocalPrivateFields first width v, ∏ m : G.LocalMap first v,
        F m.motif m.party (G.localMapInput width pos next v z y m) := by
  classical
  let allBits (a : G.PaddedSlot first out) : BitString (G.paddedWidth width a) :=
    if h : G.paddedEnd next first true a = v ∨ G.paddedEnd next first false a = v then
      z ⟨a, h⟩
    else fun _ => false
  let shared := (G.sharedSlotEquiv width pos).symm allBits
  let term (a : G.LocalSite first v)
      (y : (e : Private first a.val.2) → BitString (width a.val.1 e.val))
      (p : {p : Party // site first p = a.val.2}) :=
    F a.val.1 p.val (readFields first (width a.val.1) p.val p.property (shared a.val.1) y)
  calc
    _ = ∏ a : G.LocalSite first v, ∑ y, ∏ p, term a y p := rfl
    _ = ∑ y : G.LocalPrivateFields first width v, ∏ a, ∏ p, term a (y a) p :=
      Fintype.prod_sum (fun a y => ∏ p, term a y p)
    _ = _ := by
      refine sum_congr rfl fun y _ => ?_
      exact (Fintype.prod_sigma (fun m : G.LocalMap first v => term m.1 (y m.1) m.2)).symm

open scoped Classical in
/-- The actual packed tensor is a sum over its own old and private fields.
Each factor uses the old vertex or party occurrence given by its address. -/
theorem packedTensor_eq_localMaps (O : G.BundleOrder) (w : Dart X T L d → ℕ) (hd : 0 < d)
    (original : (u : OldPosition X T L d) → G.OldArgs w u → R)
    (F : (m : G.Motif) → (p : Party) → BitString (targetWidth (O.demandAt w m) p) →
      SourceFields (width m) p → R) :
    letI := fiberEnumeration (G := G) (w := w) first v
    packedTensor O w hd width pos next original F v z =
      contractLocalFactors
        (fun (a : G.FiberArgs w first v) (_ : G.LocalPrivateFields first width v)
          (u : {u // G.relocate first u = v}) => original u.val (a u))
        (fun a y (m : G.LocalMap first v) =>
          partyMaps O w hd width F (extendArgs a) m.motif m.party
            (G.localMapInput width pos next v z y m)) := by
  classical
  unfold packedTensor contractLocalFactors
  refine sum_congr rfl fun a _ => ?_
  rw [G.localTable_eq_localMaps width pos next v z, mul_sum]

/-- Fixed numerical and map data of one physical shrinking summand, with the
actual incoming network and selected layout as indices. -/
structure PackedTerm (G : Geometry X T L d) (N : G.InputNetwork R)
    (first : Bool) (out : ℕ) (next : Equiv.Perm T) where
  /-- The bundle order used when reading the original demand arguments. -/
  order : G.BundleOrder
  /-- The incoming degree is positive. -/
  degree_pos : 0 < d
  /-- The announced supply fields of each motif. -/
  width : G.Motif → Supply → ℕ
  /-- Every shared field has a positive number of subdivisions. -/
  kept_pos : ∀ e : Shared first, 0 < keptCount d out first e
  /-- The installed map entry at its own literal demand and supply arguments. -/
  entry : (m : G.Motif) → (p : Party) → BitString (targetWidth (order.demandAt N.width m) p) →
    SourceFields (width m) p → R

namespace PackedTerm

variable {G} {N : G.InputNetwork R} {next : Equiv.Perm T}
    (term : G.PackedTerm N first out next)

/-- The local tensors on the actual regularized slots of this summand. -/
def network : WidthNetwork (G.paddedEnd (out := out) next first true)
    (G.paddedEnd next first false) R :=
  WidthNetwork.ofLocal (G.paddedWidth term.width)
    (packedTensor term.order N.width term.degree_pos term.width term.kept_pos next
      (G.inputTensor N) term.entry)

open scoped Classical in
/-- Run the summation and product at one packed position with the supplied
readers for its original and map addresses. -/
noncomputable def evaluateWith (v : Position X T L)
    (old : G.FiberArgs N.width first v → G.LocalPrivateFields first term.width v →
      {u // G.relocate first u = v} → R)
    (maps : G.FiberArgs N.width first v → G.LocalPrivateFields first term.width v →
      G.LocalMap first v → R) : R :=
  letI := fiberEnumeration (G := G) (w := N.width) first v
  contractLocalFactors old maps

open scoped Classical in
/-- The actual packed coefficient agrees with any address readers that recover
the original tensor entries and the installed party-map entries. -/
theorem packedTensor_eq_evaluateWith (v : Position X T L)
    (z : (e : G.IncidentSlots (first := first) (out := out) next v) →
      BitString (G.paddedWidth term.width e.val))
    (old : G.FiberArgs N.width first v → G.LocalPrivateFields first term.width v →
      {u // G.relocate first u = v} → R)
    (maps : G.FiberArgs N.width first v → G.LocalPrivateFields first term.width v →
      G.LocalMap first v → R)
    (ho : ∀ a y u, G.inputTensor N u.val (a u) = old a y u)
    (hm : ∀ a y m, partyMaps term.order N.width term.degree_pos term.width term.entry
        (extendArgs a) m.motif m.party (G.localMapInput term.width term.kept_pos next v z y m) =
      maps a y m) :
    packedTensor term.order N.width term.degree_pos term.width term.kept_pos next
      (G.inputTensor N) term.entry v z = term.evaluateWith v old maps := by
  classical
  let := fiberEnumeration (G := G) (w := N.width) first v
  exact (G.packedTensor_eq_localMaps term.width term.kept_pos next v z
    term.order N.width term.degree_pos (G.inputTensor N) term.entry).trans
    (contractLocalFactors_congr ho hm)

end PackedTerm

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
