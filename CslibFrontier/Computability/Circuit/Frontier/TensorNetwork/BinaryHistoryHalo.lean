/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifCount
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshRegions
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryVertexIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkGridLocality
import CslibFrontier.Foundations.Data.Set.Card

/-!
# The width halo of a placement history

Fix a placement history, a set `W` of terminal arcs and a set `X` of terminal positions. To
produce the widths of the arcs of `W` and the local data at the positions of `X`, a selected
summand reads the widths of only a few input arcs, its width halo. Going backward, a shrinking
step reads the darts with an end at an old position owned by `X`, and the demand darts of every
motif whose payload is read. A refresh reads the old darts of every region whose refresh word is
read. The halo depends only on the placement history.

A shrinking level of degree `2 ^ j` adds, per arc or position read below it, the darts of the
`fiberCount j` owned old positions and the demand darts of the motifs read (`shrinkFactor`). A
refresh multiplies the count by `2 * (2 ^ port) ^ 2 + 1`: two port pairs per region, plus the
restored positions. The number of descriptor rows and refresh regions read obeys a bound of the
same form.

Through a selected iteration of `t` blocks the halo grows by at most `iterationFactor` per block,
which covers both the doubling of a block and the `divisor` positions a block places at one
target position. So it has at most `iterationFactor ^ t * (|W| + |X|)` arcs, and at most
`t * blockRowFactor * iterationFactor ^ t * (|W| + |X|)` rows and regions are read.

## Main definitions

* `ShrinkVertexHistory.need`, `BlockVertexHistory.need`: the width halo of `W` and `X`.
* `BlockVertexHistory.midArcs`: the pre-refresh arcs incident to the regions whose refresh word
  is read.
* `shrinkFactor`, `blockFactor`: its growth through a shrinking history and through a block.
* `ShrinkVertexHistory.rowCount`, `BlockVertexHistory.readCount`: the number of descriptor rows,
  and of rows and refresh regions, whose word is read.
* `BlockTables.iterationFactor`: the growth of the halo through one block of the tables.
* `BlockTables.VertexIteration.need`, `BlockTables.VertexIteration.readCount`: the width halo,
  and the number of rows and regions read, through a selected iteration.

## Main results

* `ShrinkVertexHistory.ncard_need`: the halo through a shrinking history has at most
  `shrinkFactor js * (|W| + |X|)` arcs.
* `BlockVertexHistory.ncard_need`: the halo through a block has at most
  `blockFactor port js * (|W| + |X|)` arcs.
* `BlockVertexHistory.ncard_midArcs_add_le`: a block reads at most
  `(2 * (2 ^ port) ^ 2 + 1) * (|W| + |X|)` arcs and positions before its refresh.
* `BlockVertexHistory.readCount_le`: the same kind of bound for the words read by a block.
* `BlockTables.VertexIteration.ncard_need`, `BlockTables.VertexIteration.readCount_le`: the halo
  through `t` blocks has at most `iterationFactor ^ t * (|W| + |X|)` arcs, and at most
  `t * blockRowFactor * iterationFactor ^ t * (|W| + |X|)` rows and regions are read.

## References

* [OpenAI2026EuclideanSpectrum], proof of Theorem “Iterated compression”,
  `build/compressor.tex` lines 543–545, and “Computing the local contraction records”,
  lines 594–597. The paper bounds the preimages, maps and fields read per position and iterates
  this down the tree of local contractions; the bounds here count that backward read.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry Cslib.ForMathlib.Set

/-- The growth of the width halo through a list of shrinking levels. -/
def shrinkFactor : List ℕ → ℕ
  | [] => 1
  | j :: js => (2 * 2 ^ j * fiberCount j + (quarter (2 ^ j) + 1) * (3 * roleCount j)) *
      divisor js + (quarter (2 ^ j) + 1) * shrinkFactor js

private example : shrinkFactor [0] = 73 := by decide

/-- The growth of the row halo through a list of shrinking levels. -/
def rowFactor : List ℕ → ℕ
  | [] => 0
  | j :: js => 3 * roleCount j * divisor js + shrinkFactor js + rowFactor js

/-- The growth of the width halo through one block: its shrinking levels, times the refresh
factor `2 * (2 ^ port) ^ 2 + 1`, which counts two port pairs per region and the restored
positions. -/
def blockFactor (port : ℕ) (js : List ℕ) : ℕ := shrinkFactor js * (2 * (2 ^ port) ^ 2 + 1)

/-- The number of rows and regions read in one block per arc or position of its halo. -/
def blockRowFactor (port : ℕ) (js : List ℕ) : ℕ := rowFactor js * (2 * (2 ^ port) ^ 2 + 1) + 1

/-- The halo factor of a shrinking history is positive. -/
private theorem one_le_shrinkFactor : ∀ js, 1 ≤ shrinkFactor js
  | [] => le_rfl
  | _ :: js =>
    Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (one_le_shrinkFactor js)) (Nat.le_add_left _ _)

/-- The block factor is positive. -/
theorem one_le_blockFactor (port : ℕ) (js : List ℕ) : 1 ≤ blockFactor port js :=
  Nat.mul_pos (one_le_shrinkFactor js) (Nat.succ_pos _)

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The input darts of a step whose width is read: those with an end at a position of `X`, and
the demand darts of the motifs whose payload is read. -/
def NeedDart (W : Set (Arc (n * 2 ^ tagBits (2 ^ j)) out r))
    (X : Set (Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r))
    (e : Dart (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) : Prop :=
  (∃ y ∈ X, step.geometry.place step.layout e = step.outputNumbering.nodes.symm y ∨
      step.geometry.place step.layout (step.geometry.move e) =
        step.outputNumbering.nodes.symm y) ∨
    ∃ m, step.NeedMotif W X m ∧ (relativeBundleOrder step.geometry).DemandDart m e

/-- The destination of an input dart is placed with the old tensor at the destination. -/
private theorem place_move_site (a : Arc n (2 ^ j) (shrinkBits j r)) :
    step.outputNumbering.nodes (step.geometry.place step.layout (step.geometry.move
      (step.inputNumbering.edges a))) =
      step.place (site (A.route a)) := by
  rw [step.place_site, step.inputNumbering_route]

/-- **Arcs read by one step.** The darts of the owned old positions, and the demand darts of the
motifs whose rows are read. -/
private theorem ncard_needDart (W : Set (Arc (n * 2 ^ tagBits (2 ^ j)) out r))
    (X : Set (Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)) :
    {a | step.NeedDart W X (step.inputNumbering.edges a)}.ncard ≤
      2 * 2 ^ j * fiberCount j * X.ncard +
        (quarter (2 ^ j) + 1) * (3 * roleCount j * X.ncard + W.ncard) := by
  let input := step.inputNumbering
  let O := relativeBundleOrder step.geometry
  let S₁ : Set (Arc n (2 ^ j) (shrinkBits j r)) := site ⁻¹' (step.place ⁻¹' X)
  let g (p : step.geometry.Motif × Option (Fin (quarter (2 ^ j)))) :=
    p.2.elim (O.cdArc (O.motifOrder.symm p.1).1 (O.motifOrder.symm p.1).2)
      (O.abArc (O.motifOrder.symm p.1).1)
  let P : Set (step.geometry.Motif × Option (Fin (quarter (2 ^ j)))) :=
    {m | step.NeedMotif W X m} ×ˢ Set.univ
  have h₁ : S₁.ncard ≤ 2 ^ j * (fiberCount j * X.ncard) := by
    have h := ncard_setOf_fst_mem_le (RefreshNumbering.bundleCoordinates (n := n) (p := j)
      (r := shrinkBits j r)) (step.place ⁻¹' X)
    rw [Nat.card_fin] at h
    exact h.trans (Nat.mul_le_mul_left _
      (ncard_preimage_le_of_card_fiber_le (fun v => (step.card_fiber v).le) X))
  have h₂ : (A.route ⁻¹' S₁).ncard ≤ S₁.ncard :=
    Set.ncard_le_ncard_of_injOn A.route (fun _ h => h) A.route.injective.injOn
  have h₃ : (input.edges ⁻¹' (g '' P)).ncard ≤
      (quarter (2 ^ j) + 1) * (3 * roleCount j * X.ncard + W.ncard) := by
    have hP : P.ncard = (quarter (2 ^ j) + 1) * {m | step.NeedMotif W X m}.ncard := by
      rw [Set.ncard_prod, Set.ncard_univ, Finite.card_option, Nat.card_fin, Nat.mul_comm]
    exact (Set.ncard_le_ncard_of_injOn input.edges (t := g '' P) (fun _ h => h)
      input.edges.injective.injOn).trans (le_trans Set.ncard_image_le
        (hP.trans_le (Nat.mul_le_mul_left _ (step.ncard_needMotif W X))))
  have hsub : {a | step.NeedDart W X (input.edges a)} ⊆
      S₁ ∪ A.route ⁻¹' S₁ ∪ input.edges ⁻¹' (g '' P) := by
    rintro a (⟨y, hy, he | he⟩ | ⟨m, hm, ⟨i, he⟩ | he⟩)
    · exact Or.inl (Or.inl (by
        simpa only [S₁, input, Set.mem_preimage, step.place_site, he,
          Equiv.apply_symm_apply] using hy))
    · exact Or.inl (Or.inr (by
        simpa only [S₁, input, Set.mem_preimage, ← step.place_move_site, he,
          Equiv.apply_symm_apply] using hy))
    · exact Or.inr ⟨(m, some i), ⟨hm, Set.mem_univ _⟩, he.symm⟩
    · exact Or.inr ⟨(m, none), ⟨hm, Set.mem_univ _⟩, he.symm⟩
  refine (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans ?_)
  rw [Nat.mul_assoc 2, Nat.mul_assoc 2, Nat.mul_assoc _ (fiberCount j), two_mul]
  exact Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add h₁ (h₂.trans h₁))) h₃

end ShrinkVertexStep

namespace ShrinkVertexHistory

variable {port suffix : ℕ}

/-- **The width halo of a shrinking history.** The input arcs whose widths a selected summand
reads, to produce the widths of the terminal arcs in `W` and the local data at the terminal
positions in `X`. It depends only on the placement history. -/
def need : {js : List ℕ} → {n : ℕ} → {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A C →
    Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)) →
    Set (Fin (beforeRefresh js n) × BitString (port + suffix)) →
    Set (Arc n (2 ^ js.headD port) (laneBits port suffix js))
  | _, _, _, _, .nil _, W, _ => W
  | _, _, _, _, .cons step rest, W, X =>
    {a | step.NeedDart (rest.need W X) {y | rest.place y ∈ X} (step.inputNumbering.edges a)}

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
    {m | step.NeedMotif (rest.need W X) {y | rest.place y ∈ X} m}.ncard + rest.rowCount W X

/-- The old positions owned by `X` number at most `divisor js` per position of `X`. -/
private theorem ncard_preimage_place_le {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C)
    (W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)))
    (X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))) :
    {y | hist.place y ∈ X}.ncard ≤ divisor js * (W.ncard + X.ncard) :=
  (ncard_preimage_le_of_card_fiber_le (fun v => (hist.card_fiber v).le) X).trans
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

/-- **The size of the width halo of a shrinking history.** The halo of `W` and `X` through a
shrinking history with degrees `js` has at most `shrinkFactor js * (|W| + |X|)` arcs. -/
theorem ncard_need : ∀ {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C)
    (W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)))
    (X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))),
    (hist.need W X).ncard ≤ shrinkFactor js * (W.ncard + X.ncard)
  | _, _, _, _, .nil _, W, X => by
    change W.ncard ≤ 1 * (W.ncard + X.ncard)
    simp
  | j :: js, _, _, _, .cons step rest, W, X => by
    have hX : {y | rest.place y ∈ X}.ncard ≤ divisor js * (W.ncard + X.ncard) :=
      rest.ncard_preimage_place_le W X
    have hW : (rest.need W X).ncard ≤ shrinkFactor js * (W.ncard + X.ncard) := ncard_need rest W X
    refine (step.ncard_needDart (rest.need W X) {y | rest.place y ∈ X}).trans
      ((Nat.add_le_add (Nat.mul_le_mul_left _ hX) (Nat.mul_le_mul_left _
        (Nat.add_le_add (Nat.mul_le_mul_left _ hX) hW))).trans (le_of_eq ?_))
    rw [shrinkFactor]
    ring

/-- **The number of rows read from a shrinking tape.** -/
private theorem rowCount_le : ∀ {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C)
    (W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)))
    (X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))),
    hist.rowCount W X ≤ rowFactor js * (W.ncard + X.ncard)
  | _, _, _, _, .nil _, _, _ => Nat.zero_le _
  | j :: js, _, _, _, .cons step rest, W, X => by
    rw [rowFactor, Nat.add_mul, Nat.add_mul, Nat.mul_assoc (3 * _)]
    exact Nat.add_le_add
      ((step.ncard_needMotif (rest.need W X) {y | rest.place y ∈ X}).trans
        (Nat.add_le_add (Nat.mul_le_mul_left _ (rest.ncard_preimage_place_le W X))
          (rest.ncard_need W X)))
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

/-- The pre-refresh arcs whose widths are read: the old darts leaving or entering a region
whose refresh word is read. -/
def midArcs (W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix))
    (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) :
    Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)) :=
  RefreshNumbering.incidentArcs place.middle (RefreshNumbering.regions W X)

/-- **The width halo of a block.** The input arcs whose widths a selected block reads to produce
the widths of the arcs of `W` and the local data at the positions of `X`. -/
def need (W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix))
    (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) :
    Set (Arc n (2 ^ js.headD port) (laneBits port suffix js)) :=
  place.shrinking.need (place.midArcs W X) (RefreshNumbering.vertices _ port suffix ⁻¹' X)

/-- **Words read by a block.** The descriptor rows whose payload is read and the refresh
regions whose word is read. -/
noncomputable def readCount (W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix))
    (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) : ℕ :=
  place.shrinking.rowCount (place.midArcs W X) (RefreshNumbering.vertices _ port suffix ⁻¹' X) +
    (RefreshNumbering.regions W X).ncard

/-- **The arcs and positions a block reads before its refresh.** The old darts of the read
regions and the pre-refresh positions restored into `X` number at most
`(2 * (2 ^ port) ^ 2 + 1) * (|W| + |X|)`. -/
theorem ncard_midArcs_add_le (W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix))
    (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) :
    (place.midArcs W X).ncard + (RefreshNumbering.vertices _ port suffix ⁻¹' X).ncard ≤
      (2 * (2 ^ port) ^ 2 + 1) * (W.ncard + X.ncard) := by
  rw [Nat.succ_mul]
  exact Nat.add_le_add ((RefreshNumbering.ncard_incidentArcs _ _).trans
      (Nat.mul_le_mul_left _ (RefreshNumbering.ncard_regions W X)))
    ((Set.ncard_le_ncard_of_injOn (RefreshNumbering.vertices _ port suffix) (fun _ h => h)
      (Equiv.injective _).injOn).trans
      (Nat.le_add_left _ _))

/-- **The size of the width halo of a block.** The halo of `W` and `X` through a block has at
most `blockFactor port js * (|W| + |X|)` arcs. -/
theorem ncard_need (W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix))
    (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) :
    (place.need W X).ncard ≤ blockFactor port js * (W.ncard + X.ncard) := by
  rw [blockFactor, Nat.mul_assoc]
  exact (place.shrinking.ncard_need _ _).trans
    (Nat.mul_le_mul_left _ (place.ncard_midArcs_add_le W X))

/-- **The number of words read by a block.** A block reads at most
`blockRowFactor port js * (|W| + |X|)` descriptor rows and refresh regions. -/
theorem readCount_le (W : Set (Arc (beforeRefresh js n * 2 ^ port) d₀ suffix))
    (X : Set (Fin (beforeRefresh js n * 2 ^ port) × BitString suffix)) :
    place.readCount W X ≤ blockRowFactor port js * (W.ncard + X.ncard) := by
  rw [blockRowFactor, Nat.succ_mul, Nat.mul_assoc]
  exact Nat.add_le_add
    ((place.shrinking.rowCount_le _ _).trans
      (Nat.mul_le_mul_left _ (place.ncard_midArcs_add_le W X)))
    (RefreshNumbering.ncard_regions W X)

end BlockVertexHistory

namespace BlockTables

variable {K D : Type} [Fintype D] (B : BlockTables K D)

/-- **The per-block halo factor of the tables.** It is at least the factor `2 * blockFactor` by
which a block can multiply the width halo and the positions it reads, and at least the number
`divisor` of positions a block places at one target position. -/
def iterationFactor : ℕ := 2 * blockFactor B.port B.degrees * (divisor B.degrees + 1)

/-- The per-block factor absorbs the doubling of a block. -/
theorem two_mul_blockFactor_le : 2 * blockFactor B.port B.degrees ≤ B.iterationFactor :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

/-- The per-block factor absorbs the fiber of a block. -/
theorem divisor_le_iterationFactor : divisor B.degrees ≤ B.iterationFactor :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.succ_pos 1) (one_le_blockFactor _ _)))

/-- The per-block factor is at least two. -/
theorem two_le_iterationFactor : 2 ≤ B.iterationFactor :=
  (Nat.mul_le_mul_left 2 (one_le_blockFactor _ _)).trans B.two_mul_blockFactor_le

namespace VertexIteration

variable {B} {r : ℕ}

/-- **The width halo of a placement history.** The input arcs whose widths a selected iteration
reads to produce the widths of the terminal arcs of `W` and the local data at the terminal
positions of `X`. -/
def need : {t n : ℕ} → {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r} → VertexIteration B r t A F →
    Set (Arc (B.outputBases t n) (2 ^ B.degrees.headD B.port) r) →
    Set (Fin (B.outputBases t n) × BitString r) →
    Set (Arc n (2 ^ B.degrees.headD B.port) (B.inputLanes r t))
  | _, _, _, _, .nil _, W, _ => W
  | _, _, _, _, .cons block rest, W, X => block.need (rest.need W X) {y | rest.place y ∈ X}

/-- A block reads the later width halo together with the positions placed in the target. -/
private theorem ncard_block_inputs_le {t n : ℕ}
    {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    (history : VertexIteration B r t A F)
    (W : Set (Arc (B.outputBases t n) (2 ^ B.degrees.headD B.port) r))
    (X : Set (Fin (B.outputBases t n) × BitString r))
    (hw : (history.need W X).ncard ≤ B.iterationFactor ^ t * (W.ncard + X.ncard)) :
    (history.need W X).ncard + {y | history.place y ∈ X}.ncard ≤
        2 * (B.iterationFactor ^ t * (W.ncard + X.ncard)) := by
  rw [two_mul]
  exact Nat.add_le_add hw
    ((ncard_preimage_le_of_card_fiber_le (fun v => (history.card_fiber v).le) X).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left B.divisor_le_iterationFactor _) (Nat.le_add_left _ _)))

/-- **The halo size bound.** Through `t` blocks, the width halo of `W` and `X` has at most
`iterationFactor ^ t * (|W| + |X|)` arcs. -/
theorem ncard_need : ∀ {t n : ℕ} {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    (history : VertexIteration B r t A F)
    (W : Set (Arc (B.outputBases t n) (2 ^ B.degrees.headD B.port) r))
    (X : Set (Fin (B.outputBases t n) × BitString r)),
    (history.need W X).ncard ≤ B.iterationFactor ^ t * (W.ncard + X.ncard)
  | _, _, _, _, .nil _, W, X => by
    change W.ncard ≤ B.iterationFactor ^ 0 * (W.ncard + X.ncard)
    simp
  | t + 1, _, _, _, .cons block rest, W, X => by
    have inputs := rest.ncard_block_inputs_le W X (ncard_need rest W X)
    refine (block.ncard_need (rest.need W X) {y | rest.place y ∈ X}).trans
      ((Nat.mul_le_mul_left _ inputs).trans ?_)
    rw [← Nat.mul_assoc, Nat.mul_comm _ 2, pow_succ', Nat.mul_assoc B.iterationFactor]
    exact Nat.mul_le_mul_right _ B.two_mul_blockFactor_le

/-- **Words read by a selected iteration.** The descriptor rows and refresh regions of every
block whose word is read, for the terminal arcs `W` and positions `X`. -/
noncomputable def readCount : {t n : ℕ} →
    {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)} →
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r} → VertexIteration B r t A F →
    Set (Arc (B.outputBases t n) (2 ^ B.degrees.headD B.port) r) →
    Set (Fin (B.outputBases t n) × BitString r) → ℕ
  | _, _, _, _, .nil _, _, _ => 0
  | _, _, _, _, .cons block rest, W, X =>
    block.readCount (rest.need W X) {y | rest.place y ∈ X} + rest.readCount W X

/-- **The read size bound.** Through `t` blocks, at most
`t * blockRowFactor * iterationFactor ^ t * (|W| + |X|)` descriptor rows and refresh regions are
read. -/
theorem readCount_le : ∀ {t n : ℕ}
    {A : Level n (2 ^ B.degrees.headD B.port) (B.inputLanes r t)}
    {F : Level (B.outputBases t n) (2 ^ B.degrees.headD B.port) r}
    (history : VertexIteration B r t A F)
    (W : Set (Arc (B.outputBases t n) (2 ^ B.degrees.headD B.port) r))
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

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
