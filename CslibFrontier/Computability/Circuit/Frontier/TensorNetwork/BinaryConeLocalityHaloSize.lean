/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryConeLocalityHaloIteration
import CslibFrontier.Foundations.Data.Set.Card

/-!
# The size of the halo

The width halo of `W` and `X` through `t` blocks has at most `C ^ t * (|W| + |X|)` arcs, where
`C` depends only on the block tables. Each shrinking level multiplies the halo by the number of
demand darts of a motif, the number of sites of motifs at a position and the fiber of the
placement. A refresh multiplies it by twice the square of the number of ports. The number of
descriptor rows and refresh regions read obeys the same kind of bound.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace HaloCount

variable {α β γ : Type*}

/-- A preimage is at most the fiber bound times the image set. -/
theorem ncard_preimage_le [Finite α] [Finite β] (f : α → β) (U : Set β) (k : ℕ)
    (hk : ∀ b, (f ⁻¹' {b}).ncard ≤ k) : (f ⁻¹' U).ncard ≤ k * U.ncard := by
  refine (Set.ncard_le_mul_ncard_image (Set.toFinite _) f k ?_).trans
    (Nat.mul_le_mul_left _ (Set.ncard_le_ncard (Set.image_preimage_subset f U)))
  intro b _
  refine (Set.ncard_le_ncard ?_).trans (hk b)
  exact fun _ ha => ha.2

/-- A fiber injecting into a finite type is at most its cardinality. -/
theorem ncard_fiber_le [Finite α] [Finite γ] (f : α → β) (b : β) (g : α → γ)
    (hg : Set.InjOn g (f ⁻¹' {b})) : (f ⁻¹' {b}).ncard ≤ Nat.card γ := by
  rw [← Set.ncard_univ]
  exact Set.ncard_le_ncard_of_injOn g (fun _ _ => Set.mem_univ _) hg

/-- Counting first coordinates in a product numbering costs one copy of the second factor. -/
private theorem ncard_first_le [Finite α] [Finite β] [Finite γ] (e : α ≃ β × γ) (U : Set β) :
    {a | (e a).1 ∈ U}.ncard ≤ Nat.card γ * U.ncard := by
  refine ncard_preimage_le (fun a => (e a).1) U _ fun y =>
    ncard_fiber_le _ y (fun a => (e a).2) ?_
  intro a ha b hb h
  exact e.injective (Prod.ext (Eq.trans ha (Eq.symm hb)) h)

/-- An injective preimage is at most the image set. -/
theorem ncard_preimage_injective_le [Finite α] [Finite β] {f : α → β} (hf : f.Injective)
    (U : Set β) : (f ⁻¹' U).ncard ≤ U.ncard :=
  Set.ncard_le_ncard_of_injOn f (fun _ h => h) hf.injOn

/-- The fiber of a map as a set has the cardinality of its subtype. -/
theorem ncard_fiber_eq [Finite α] (f : α → β) (b : β) :
    (f ⁻¹' {b}).ncard = Nat.card {a // f a = b} := by
  rw [← Nat.card_coe_set_eq]
  rfl

end HaloCount

open HaloCount

namespace BinaryLane

open Geometry

/-- Motifs with a given site at a given position of a shrinking level of degree `2 ^ j`. -/
abbrev roleCount (j : ℕ) := 2 ^ j * (3 * (2 ^ (2 * 2 ^ j + 1) * 2 ^ j / 4))

/-- Old positions owned by a position after a shrinking level of degree `2 ^ j`. -/
abbrev fiberCount (j : ℕ) := 2 ^ (2 * 2 ^ j + 1) * 2 ^ j

/-- The growth of the width halo through a list of shrinking levels. -/
def shrinkFactor : List ℕ → ℕ
  | [] => 1
  | j :: js => (2 * 2 ^ j * fiberCount j + (quarter (2 ^ j) + 1) * (3 * roleCount j)) *
      divisor js + (quarter (2 ^ j) + 1) * shrinkFactor js

/-- The halo factor of a nonempty list of levels. -/
theorem shrinkFactor_cons (j : ℕ) (js : List ℕ) : shrinkFactor (j :: js) =
    (2 * 2 ^ j * fiberCount j + (quarter (2 ^ j) + 1) * (3 * roleCount j)) * divisor js +
      (quarter (2 ^ j) + 1) * shrinkFactor js := rfl

/-- The halo factor of a shrinking history is positive. -/
theorem one_le_shrinkFactor : ∀ js, 1 ≤ shrinkFactor js
  | [] => le_rfl
  | j :: js => by
    simp only [shrinkFactor]
    exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (one_le_shrinkFactor js))
      (Nat.le_add_left _ _)

/-- The growth of the row halo through a list of shrinking levels. -/
def rowFactor : List ℕ → ℕ
  | [] => 0
  | j :: js => 3 * roleCount j * divisor js + shrinkFactor js + rowFactor js

/-- The row factor of a nonempty list of levels. -/
theorem rowFactor_cons (j : ℕ) (js : List ℕ) :
    rowFactor (j :: js) = 3 * roleCount j * divisor js + shrinkFactor js + rowFactor js := rfl

/-- The growth of the width halo through one block: its shrinking levels and the refresh, which
reads two ports at both ends of each port pair of a region. -/
def blockFactor (port : ℕ) (js : List ℕ) : ℕ := shrinkFactor js * (2 * (2 ^ port) ^ 2 + 1)

/-- The number of rows and regions read in one block per arc or position of its halo. -/
def blockRowFactor (port : ℕ) (js : List ℕ) : ℕ := rowFactor js * (2 * (2 ^ port) ^ 2 + 1) + 1

/-- The block factor is positive. -/
theorem one_le_blockFactor (port : ℕ) (js : List ℕ) : 1 ≤ blockFactor port js :=
  Nat.mul_pos (one_le_shrinkFactor js) (Nat.succ_pos _)

namespace ShrinkVertexStep

open Geometry

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The destination of an input dart is placed with the old tensor at the destination. -/
theorem place_move_site (a : Arc n (2 ^ j) (shrinkBits j r)) :
    step.outputNumbering.nodes (step.geometry.place step.layout (step.geometry.move
      (step.inputNumbering.edges a))) =
      step.place (site (A.route a)) := by
  rw [step.place_site, step.inputNumbering_route]

/-- The motif owning an output slot, if any. -/
def slotMotif (b : Arc (n * 2 ^ tagBits (2 ^ j)) out r) : Option step.geometry.Motif :=
  match step.outputNumbering.edges.symm b with
  | .inl ⟨_, m, _⟩ => some m
  | .inr _ => none

/-- **Rows read by one step.** At most `3 * roleCount j` motifs per position of `X`, and one
motif per output arc of `W`. -/
theorem ncard_needMotif (W : Set (Arc (n * 2 ^ tagBits (2 ^ j)) out r))
    (X : Set (Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)) :
    {m | step.NeedMotif W X m}.ncard ≤ 3 * roleCount j * X.ncard + W.ncard := by
  let atSite (s : SixPartyLayout.Site) :=
    (fun m => step.outputNumbering.nodes (step.geometry.roleSite step.layout m s)) ⁻¹' X
  have hsite (s) : (atSite s).ncard ≤ roleCount j * X.ncard := by
    refine ncard_preimage_le _ X _ fun y => le_of_eq ?_
    rw [ncard_fiber_eq]
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun m =>
      (Equiv.eq_symm_apply _).symm)).trans ?_
    exact step.geometry.card_roleSite step.layout s _
  have hslot : (some ⁻¹' (step.slotMotif '' W)).ncard ≤ W.ncard :=
    (ncard_preimage_injective_le (Option.some_injective _) _).trans (Set.ncard_image_le)
  have hsub : {m | step.NeedMotif W X m} ⊆
      atSite .merged ∪ atSite .opposite ∪ atSite .remote ∪ some ⁻¹' (step.slotMotif '' W) := by
    rintro m (⟨y, hy, s, hs⟩ | ⟨b, hb, s, i, hs⟩)
    · have hm : m ∈ atSite s := by
        change step.outputNumbering.nodes _ ∈ X
        rw [hs, Equiv.apply_symm_apply]
        exact hy
      cases s
      · exact Or.inl (Or.inl (Or.inl hm))
      · exact Or.inl (Or.inl (Or.inr hm))
      · exact Or.inl (Or.inr hm)
    · refine Or.inr ⟨b, hb, ?_⟩
      simp only [slotMotif, hs]
  refine (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans ?_)
  rw [Nat.mul_assoc 3, Nat.succ_mul 2, two_mul]
  exact Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (hsite .merged) (hsite .opposite)))
    (hsite .remote))) hslot

/-- **Arcs read by one step.** The darts of the owned old positions, and the demand darts of the
motifs whose rows are read. -/
theorem ncard_needDart (W : Set (Arc (n * 2 ^ tagBits (2 ^ j)) out r))
    (X : Set (Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)) :
    {a | step.NeedDart W X
      (step.inputNumbering.edges a)}.ncard ≤
      2 * 2 ^ j * fiberCount j * X.ncard +
        (quarter (2 ^ j) + 1) * (3 * roleCount j * X.ncard + W.ncard) := by
  let input := step.inputNumbering
  let O := relativeBundleOrder step.geometry
  let S₁ : Set (Arc n (2 ^ j) (shrinkBits j r)) := site ⁻¹' (step.place ⁻¹' X)
  let g (p : step.geometry.Motif × Option (Fin (quarter (2 ^ j)))) :=
    p.2.elim (O.cdArc (O.motifOrder.symm p.1).1 (O.motifOrder.symm p.1).2)
      (O.abArc (O.motifOrder.symm p.1).1)
  let P : Set (step.geometry.Motif × Option (Fin (quarter (2 ^ j)))) :=
    Prod.fst ⁻¹' {m | step.NeedMotif W X m}
  have h₁ : S₁.ncard ≤ 2 ^ j * (fiberCount j * X.ncard) := by
    have bound := ncard_first_le (RefreshNumbering.bundleCoordinates (n := n) (p := j)
      (r := shrinkBits j r)) (step.place ⁻¹' X)
    rw [Nat.card_fin] at bound
    exact bound.trans (Nat.mul_le_mul_left _ (ncard_preimage_le step.place X _ fun y => by
      rw [ncard_fiber_eq, step.card_fiber]))
  have h₂ : (A.route ⁻¹' S₁).ncard ≤ S₁.ncard :=
    ncard_preimage_injective_le (Equiv.injective _) _
  have h₃ : (input.edges ⁻¹' (g '' P)).ncard ≤
      (quarter (2 ^ j) + 1) * (3 * roleCount j * X.ncard + W.ncard) := by
    have bound := ncard_first_le
      (Equiv.refl (step.geometry.Motif × Option (Fin (quarter (2 ^ j)))))
      {m | step.NeedMotif W X m}
    rw [Finite.card_option, Nat.card_fin] at bound
    exact (ncard_preimage_injective_le input.edges.injective _).trans
      ((Set.ncard_image_le).trans (bound.trans (Nat.mul_le_mul_left _ (step.ncard_needMotif W X))))
  have hsub : {a | step.NeedDart W X (input.edges a)} ⊆
      S₁ ∪ A.route ⁻¹' S₁ ∪ input.edges ⁻¹' (g '' P) := by
    rintro a (⟨y, hy, he | he⟩ | ⟨m, hm, ⟨i, he⟩ | he⟩)
    · refine Or.inl (Or.inl ?_)
      change step.place (site a) ∈ X
      rw [step.place_site, he, Equiv.apply_symm_apply]
      exact hy
    · refine Or.inl (Or.inr ?_)
      change step.place (site (A.route a)) ∈ X
      rw [← step.place_move_site, he, Equiv.apply_symm_apply]
      exact hy
    · exact Or.inr ⟨(m, some i), hm, he.symm⟩
    · exact Or.inr ⟨(m, none), hm, he.symm⟩
  calc {a | step.NeedDart W X (input.edges a)}.ncard
      ≤ (S₁ ∪ A.route ⁻¹' S₁ ∪ input.edges ⁻¹' (g '' P)).ncard := Set.ncard_le_ncard hsub
    _ ≤ S₁.ncard + (A.route ⁻¹' S₁).ncard + (input.edges ⁻¹' (g '' P)).ncard :=
        (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ _ := by
      rw [Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.mul_assoc _ (fiberCount j), two_mul]
      exact Nat.add_le_add (Nat.add_le_add h₁ (h₂.trans h₁)) h₃

end ShrinkVertexStep

namespace ShrinkVertexHistory

variable {port suffix : ℕ}

/-- **Width halo of a shrinking history.** -/
theorem ncard_need : ∀ {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C)
    (W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)))
    (X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))),
    (hist.need W X).ncard ≤ shrinkFactor js * (W.ncard + X.ncard)
  | _, _, _, _, .nil _, W, X => by
    change W.ncard ≤ 1 * (W.ncard + X.ncard)
    rw [one_mul]
    exact Nat.le_add_right _ _
  | j :: js, _, _, _, .cons step rest, W, X => by
    have h := step.ncard_needDart (rest.need W X) {y | rest.place y ∈ X}
    have hX : {y | rest.place y ∈ X}.ncard ≤ divisor js * (W.ncard + X.ncard) :=
      (ncard_preimage_le rest.place X _ fun y => by rw [ncard_fiber_eq, rest.card_fiber]).trans
        (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    have hW : (rest.need W X).ncard ≤ shrinkFactor js * (W.ncard + X.ncard) :=
      ncard_need rest W X
    refine h.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ hX) (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_left _ hX) hW))).trans (le_of_eq ?_))
    rw [shrinkFactor_cons]
    ring

/-- **Rows read from a shrinking tape.** The number of descriptor rows whose payload a selected
summand reads, at all levels, for the terminal arcs `W` and positions `X`. -/
noncomputable def rowCount : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A C →
    Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)) →
    Set (Fin (beforeRefresh js n) × BitString (port + suffix)) → ℕ
  | _, _, _, _, .nil _, _, _ => 0
  | _, _, _, _, .cons step rest, W, X =>
    {m | step.NeedMotif (rest.need W X) {y | rest.place y ∈ X} m}.ncard +
      rest.rowCount W X

/-- **Row halo of a shrinking history.** -/
theorem rowCount_le : ∀ {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C)
    (W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)))
    (X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))),
    hist.rowCount W X ≤ rowFactor js * (W.ncard + X.ncard)
  | _, _, _, _, .nil _, _, _ => Nat.zero_le _
  | j :: js, _, _, _, .cons step rest, W, X => by
    have hm := step.ncard_needMotif (rest.need W X) {y | rest.place y ∈ X}
    have hX : {y | rest.place y ∈ X}.ncard ≤ divisor js * (W.ncard + X.ncard) :=
      (ncard_preimage_le rest.place X _ fun y => by rw [ncard_fiber_eq, rest.card_fiber]).trans
        (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
    rw [rowFactor_cons, Nat.add_mul, Nat.add_mul, Nat.mul_assoc (3 * _)]
    exact Nat.add_le_add
      (hm.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hX) (rest.ncard_need W X)))
      (rowCount_le rest W X)

end ShrinkVertexHistory

namespace BlockVertexHistory

open PortRefresh

variable {D : Type} {port d₀ pad suffix n : ℕ}
  {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
  {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
  {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}
  (place : BlockVertexHistory ports hn nl slots js A F)

/-- **Refresh regions read by a block.** One per position of `X` and one per arc of `W`. -/
theorem ncard_regions (W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix))
    (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) :
    (place.regions W X).ncard ≤ W.ncard + X.ncard := by
  rw [Nat.add_comm]
  exact (Set.ncard_union_le _ _).trans (Nat.add_le_add Set.ncard_image_le Set.ncard_image_le)

/-- **Pre-refresh arcs read by a block.** At most twice the square of the number of ports per
read region. -/
theorem ncard_midArcs (W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix))
    (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) :
    (place.midArcs W X).ncard ≤ 2 * (2 ^ port) ^ 2 * (W.ncard + X.ncard) := by
  let input := RefreshNumbering.input place.middle
  let base := RefreshNumbering.base place.middle
  let R := place.regions W X
  have bound (σ : Equiv.Perm ((Fin (beforeRefresh js n) × BitString suffix) × Fin (2 ^ port))) :
      {a | (σ (input.edges a).1).1 ∈ R}.ncard ≤ (2 ^ port) ^ 2 * R.ncard := by
    have h := ncard_first_le
      (input.edges.trans ((σ.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))) R
    rwa [Nat.card_prod, Nat.card_fin, ← sq] at h
  refine (Set.ncard_union_le _ _).trans
    ((Nat.add_le_add (bound (Equiv.refl _)) (bound base)).trans ?_)
  rw [← two_mul, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (place.ncard_regions W X)

/-- Pre-refresh positions restored into `X`: at most `X`. -/
theorem ncard_midPositions (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) :
    (place.midPositions X).ncard ≤ X.ncard :=
  ncard_preimage_injective_le (RefreshNumbering.vertices place.middle ports hn nl slots).injective X

private theorem ncard_middle_le (W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix))
    (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) :
    (place.midArcs W X).ncard + (place.midPositions X).ncard ≤
      (2 * (2 ^ port) ^ 2 + 1) * (W.ncard + X.ncard) := by
  rw [Nat.succ_mul]
  exact Nat.add_le_add (place.ncard_midArcs W X)
    ((place.ncard_midPositions X).trans (Nat.le_add_left _ _))

/-- **Width halo of a block.** -/
theorem ncard_need (W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix))
    (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) :
    (place.need W X).ncard ≤ blockFactor port js * (W.ncard + X.ncard) := by
  rw [blockFactor, Nat.mul_assoc]
  exact (place.shrinking.ncard_need _ _).trans (Nat.mul_le_mul_left _ (place.ncard_middle_le W X))

/-- **Words read by a block.** The descriptor rows whose payload is read and the refresh
regions whose word is read. -/
noncomputable def readCount (W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix))
    (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) : ℕ :=
  place.shrinking.rowCount (place.midArcs W X) (place.midPositions X) + (place.regions W X).ncard

/-- **Read halo of a block.** -/
theorem readCount_le (W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix))
    (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) :
    place.readCount W X ≤ blockRowFactor port js * (W.ncard + X.ncard) := by
  rw [blockRowFactor, Nat.succ_mul, Nat.mul_assoc]
  exact Nat.add_le_add
    ((place.shrinking.rowCount_le _ _).trans (Nat.mul_le_mul_left _ (place.ncard_middle_le W X)))
    (place.ncard_regions W X)

end BlockVertexHistory

namespace BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (B : BlockTables K D)

/-- **The per-block halo factor of the tables.** -/
def iterationFactor : ℕ := 2 * blockFactor B.port B.degrees * (divisor B.degrees + 1)

omit [Field K] [DecidableEq D] in
/-- The per-block factor absorbs the doubling of a block. -/
theorem two_mul_blockFactor_le : 2 * blockFactor B.port B.degrees ≤ B.iterationFactor :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

omit [Field K] [DecidableEq D] in
/-- The per-block factor absorbs the fiber of a block. -/
theorem divisor_le_iterationFactor : divisor B.degrees ≤ B.iterationFactor :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.succ_pos 1) (one_le_blockFactor _ _)))

omit [Field K] [DecidableEq D] in
/-- The per-block factor is at least two. -/
theorem two_le_iterationFactor : 2 ≤ B.iterationFactor :=
  (Nat.mul_le_mul_left 2 (one_le_blockFactor _ _)).trans B.two_mul_blockFactor_le

namespace VertexIteration

variable {B} {r : ℕ}

omit [Field K] [DecidableEq D] in
/-- A block reads the later width halo together with the positions placed in the target. -/
private theorem ncard_block_inputs_le {t n : ℕ} {A : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} (history : VertexIteration B r t A F)
    (W : Set (Arc (B.outputBases t n) B.degree r))
    (X : Set (Fin (B.outputBases t n) × BitString r))
    (hw : (history.need W X).ncard ≤ B.iterationFactor ^ t * (W.ncard + X.ncard)) :
    (history.need W X).ncard + {y | history.place y ∈ X}.ncard ≤
        2 * (B.iterationFactor ^ t * (W.ncard + X.ncard)) := by
  rw [two_mul]
  exact Nat.add_le_add hw
    ((ncard_preimage_le history.place X _ fun y => by rw [ncard_fiber_eq, history.card_fiber]).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left B.divisor_le_iterationFactor _) (Nat.le_add_left _ _)))

omit [Field K] [DecidableEq D] in
/-- **The halo size bound.** Through `t` blocks, the width halo of `W` and `X` has at most
`iterationFactor ^ t * (|W| + |X|)` arcs. -/
theorem ncard_need : ∀ {t n : ℕ} {A : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} (history : VertexIteration B r t A F)
    (W : Set (Arc (B.outputBases t n) B.degree r))
    (X : Set (Fin (B.outputBases t n) × BitString r)),
    (history.need W X).ncard ≤ B.iterationFactor ^ t * (W.ncard + X.ncard)
  | _, _, _, _, .nil _, W, X => by
    change W.ncard ≤ B.iterationFactor ^ 0 * (W.ncard + X.ncard)
    rw [pow_zero, one_mul]
    exact Nat.le_add_right _ _
  | t + 1, _, _, _, .cons block rest, W, X => by
    have inputs := rest.ncard_block_inputs_le W X (ncard_need rest W X)
    refine (block.ncard_need (rest.need W X) {y | rest.place y ∈ X}).trans
      ((Nat.mul_le_mul_left _ inputs).trans ?_)
    rw [← Nat.mul_assoc, Nat.mul_comm _ 2, pow_succ', Nat.mul_assoc B.iterationFactor]
    exact Nat.mul_le_mul_right _ B.two_mul_blockFactor_le

/-- **Words read by a selected iteration.** The descriptor rows and refresh regions of every
block whose word is read, for the terminal arcs `W` and positions `X`. -/
noncomputable def readCount : {t n : ℕ} → {A : Level n B.degree (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) B.degree r} → VertexIteration B r t A F →
    Set (Arc (B.outputBases t n) B.degree r) → Set (Fin (B.outputBases t n) × BitString r) → ℕ
  | _, _, _, _, .nil _, _, _ => 0
  | _, _, _, _, .cons block rest, W, X =>
    block.readCount (rest.need W X) {y | rest.place y ∈ X} + rest.readCount W X

omit [Field K] [DecidableEq D] in
/-- **The read size bound.** Through `t` blocks, at most
`t * blockRowFactor * iterationFactor ^ t * (|W| + |X|)` descriptor rows and refresh regions are
read. -/
theorem readCount_le : ∀ {t n : ℕ} {A : Level n B.degree (B.inputLanes r t)}
    {F : Level (B.outputBases t n) B.degree r} (history : VertexIteration B r t A F)
    (W : Set (Arc (B.outputBases t n) B.degree r))
    (X : Set (Fin (B.outputBases t n) × BitString r)),
    history.readCount W X ≤
      t * blockRowFactor B.port B.degrees * B.iterationFactor ^ t * (W.ncard + X.ncard)
  | _, _, _, _, .nil _, _, _ => Nat.zero_le _
  | t + 1, _, _, _, .cons block rest, W, X => by
    have inputs := rest.ncard_block_inputs_le W X (rest.ncard_need W X)
    have growth := B.two_le_iterationFactor
    rw [Nat.succ_mul t, Nat.add_comm (t * _), Nat.add_mul, Nat.add_mul]
    refine Nat.add_le_add ((block.readCount_le (rest.need W X) {y | rest.place y ∈ X}).trans ?_)
      ((readCount_le rest W X).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)))
    · rw [Nat.mul_assoc _ (B.iterationFactor ^ _), pow_succ', Nat.mul_assoc B.iterationFactor]
      exact Nat.mul_le_mul_left _ (inputs.trans (Nat.mul_le_mul_right _ growth))
    · exact Nat.pow_le_pow_right ((Nat.le_succ 1).trans growth) (Nat.le_succ _)

end VertexIteration

end BlockTables

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking
