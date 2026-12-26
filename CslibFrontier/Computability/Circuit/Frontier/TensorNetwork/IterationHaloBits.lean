/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryHistoryHalo
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryLayoutHistory
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationGuessBits

/-!
# The guess bits read by the halo of a selected iteration

Fix a placement history of `k` blocks, a set `W` of terminal arcs and a set `X` of terminal
positions. Going backward through the blocks, a selected iteration reads the shrinking rows of
its row halo and the refresh indices of its read regions (`BlockTables.VertexIteration.need`,
`BlockTables.VertexIteration.readCount`). All of these depend only on the placement history.

In the charged binary guess tape (`iterationBits`), each block packs its shrinking rows and
refresh indices in the order of `visitOrder`, and each word takes `stageBits growth Wd` bits at
the block's public width `Wd`. The halo bits of `W` and `X` are the positions of every bit of
every word the halo reads. So a terminal position reads at most
`k * blockRowFactor * iterationFactor ^ k` descriptor rows and refresh regions, each held in at
most `8 + 2 ^ port * |D|` words, and every word has at most
`stageBits growth Wd + k * ⌈log₂ (growth + 1)⌉` bits.

## Main definitions

* `ShrinkVertexHistory.rows`: the descriptor rows read from a shrinking tape.
* `PlacementTable.NativeBlock.shrinkWord`, `PlacementTable.NativeBlock.refreshWord`: the word of
  a block tape that holds a shrinking-row column or a refresh index.
* `PlacementTable.NativeBlock.blockWords`: the words read by one block.
* `BlockTables.VertexIteration.haloBits`, `BlockTables.VertexIteration.haloGuessBits`: the guess
  bits read for `W` and `X`, and for one terminal position.

## Main results

* `PlacementTable.NativeBlock.visitOrder_shrinkWord`,
  `PlacementTable.NativeBlock.visitOrder_refreshWord`: the visit order reads these words there.
* `PlacementTable.NativeBlock.ncard_blockWords_le`: a block reads at most
  `8 + 2 ^ port * |D|` words per row and region it reads.
* `BlockTables.VertexIteration.haloGuessBits_eq_of_layouts`: the halo guess bits depend only on
  the layout bits.
* `BlockTables.VertexIteration.card_haloGuessBits_le`: the number of halo guess bits.

## References

* [OpenAI2026EuclideanSpectrum], proof of Theorem “Iterated compression”,
  `build/compressor.tex` lines 541–545. Field lengths grow from `W` to a constant times `W + 1`
  per substep, and the records read per position are bounded; iterating both estimates down the
  tree of local contractions bounds the bits read here.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry

namespace ShrinkVertexHistory

variable {port suffix : ℕ}

/-- **Rows read from a shrinking tape.** The descriptor rows, at all levels, whose payload a
selected summand reads for the terminal arcs `W` and positions `X`. There are `rowCount` of
them at most. -/
def rows : {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A C →
    Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)) →
    Set (Fin (beforeRefresh js n) × BitString (port + suffix)) →
    Set (Fin (guessRows port suffix js n))
  | _, _, _, _, .nil _, _, _ => ∅
  | j :: js, n, _, _, .cons step rest, W, X =>
    Fin.castAdd (guessRows port suffix js (n * 2 ^ tagBits (2 ^ j))) ''
        (step.motifAt.symm '' {m | step.NeedMotif (rest.need W X) {y | rest.place y ∈ X} m}) ∪
      Fin.natAdd (ShrinkVertexStep.bundleCount n j (laneBits port suffix js) *
        (3 * quarter (2 ^ j))) '' rest.rows W X

/-- The row halo has at most `rowCount` rows. -/
private theorem ncard_rows_le : ∀ {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    (hist : ShrinkVertexHistory port suffix js A C)
    (W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)))
    (X : Set (Fin (beforeRefresh js n) × BitString (port + suffix))),
    (hist.rows W X).ncard ≤ hist.rowCount W X
  | _, _, _, _, .nil _, _, _ => by simp [rows]
  | _ :: _, _, _, _, .cons step rest, W, X => by
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (Set.ncard_image_le).trans Set.ncard_image_le
    · exact (Set.ncard_image_le).trans (ncard_rows_le rest W X)

end ShrinkVertexHistory

namespace PlacementTable.NativeBlock

open PortRefresh.BundlePlan.NativeRegionAdmission

variable {K D : Type} [Fintype D] (T : BlockTables K D) (e : D ≃ Fin (Fintype.card D))

/-- The word of a block tape that holds column `c` of shrinking row `i`. -/
def shrinkWord (r n : ℕ) (i : Fin (guessRows T.port r T.degrees n)) (c : Fin 8) :
    Fin (headWords T r n) :=
  Fin.castAdd (T.nextBases n * 2 ^ r * Fintype.card D) (finProdFinEquiv (i, c))

/-- The word of a block tape that holds the raw refresh index of region `y` at port `a` and
label `d`. -/
def refreshWord (r n : ℕ) (y : Fin (beforeRefresh T.degrees n) × BitString r)
    (a : Fin (2 ^ T.port)) (d : D) : Fin (headWords T r n) :=
  Fin.natAdd (guessRows T.port r T.degrees n * 8) (Fin.cast (stageTapes_refresh_size T r n)
    (finProdFinEquiv (finProdFinEquiv (y.1, BitString.equivFin r y.2), arcOrder e (a, d))))

/-- The visit order reads column `c` of shrinking row `i` at `shrinkWord`. -/
theorem visitOrder_shrinkWord {r n : ℕ} (w : T.SelectionTape n r)
    (i : Fin (guessRows T.port r T.degrees n)) (c : Fin 8) :
    visitOrder T e r n w (shrinkWord T r n i c) = w.1 i c := by
  change Fin.append (stageTapes T e r n w).1 (stageTapes T e r n w).2 (Fin.castAdd _ _) = _
  rw [Fin.append_left]
  simp [stageTapes, blockTapeEquiv, matrixWords]

/-- The visit order reads the refresh index of region `y` at port `a` and label `d` at
`refreshWord`. -/
theorem visitOrder_refreshWord {r n : ℕ} (w : T.SelectionTape n r)
    (y : Fin (beforeRefresh T.degrees n) × BitString r) (a : Fin (2 ^ T.port)) (d : D) :
    visitOrder T e r n w (refreshWord T e r n y a d) = w.2 y (a, d) := by
  change Fin.append (stageTapes T e r n w).1 (stageTapes T e r n w).2 (Fin.natAdd _ _) = _
  rw [Fin.append_right]
  simp [stageTapes, blockTapeEquiv, matrixWords]

variable {T}

/-- **Words read by a block.** The columns of the shrinking rows on the row halo and the raw
refresh indices of the read regions, for the arcs `W` and positions `X` after the block. -/
def blockWords {r n : ℕ} {L : Level n (2 ^ T.degrees.headD T.port) (laneBits T.port r T.degrees)}
    {F : Level (T.nextBases n) (2 ^ T.degrees.headD T.port) r} {hn : 2 ≤ 2 ^ T.port}
    {nl : ∀ j i, T.graph.neighbor j i ≠ j}
    (place : BlockVertexHistory T.graph hn nl T.slots T.degrees L F)
    (W : Set (Arc (T.nextBases n) (2 ^ T.degrees.headD T.port) r))
    (X : Set (Fin (T.nextBases n) × BitString r)) : Set (Fin (headWords T r n)) :=
  (fun (row, col) => shrinkWord T r n row col) ''
      (place.shrinking.rows (place.midArcs W X) (RefreshNumbering.vertices _ _ _ ⁻¹' X) ×ˢ
        Set.univ) ∪
    (fun (y, a, d) => refreshWord T e r n y a d) '' (RefreshNumbering.regions W X ×ˢ Set.univ)

/-- **Words read by a block, counted.** At most eight words per row of the row halo and one word
per port and label of each read region. -/
theorem ncard_blockWords_le {r n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (laneBits T.port r T.degrees)}
    {F : Level (T.nextBases n) (2 ^ T.degrees.headD T.port) r} {hn : 2 ≤ 2 ^ T.port}
    {nl : ∀ j i, T.graph.neighbor j i ≠ j}
    (place : BlockVertexHistory T.graph hn nl T.slots T.degrees L F)
    (W : Set (Arc (T.nextBases n) (2 ^ T.degrees.headD T.port) r))
    (X : Set (Fin (T.nextBases n) × BitString r)) :
    (blockWords e place W X).ncard ≤ (8 + 2 ^ T.port * Fintype.card D) * place.readCount W X := by
  refine (Set.ncard_union_le _ _).trans
    ((Nat.add_le_add Set.ncard_image_le Set.ncard_image_le).trans ?_)
  simp only [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin, BlockVertexHistory.readCount]
  rw [Nat.add_mul, Nat.mul_comm 8, Nat.mul_comm (2 ^ T.port * Fintype.card D)]
  exact Nat.add_le_add
    (Nat.mul_le_mul_right _ ((place.shrinking.ncard_rows_le _ _).trans (Nat.le_add_right _ _)))
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

end PlacementTable.NativeBlock

namespace BlockTables.VertexIteration

open PlacementTable.NativeBlock

variable {K D : Type} [Fintype D] {T : BlockTables K D} (e : D ≃ Fin (Fintype.card D))
  (growth : ℕ) {r : ℕ}

/-- **The guess bits read by the halo.** The positions, in the charged binary guess tape of
initial word width `Wd`, of every bit of every word that a selected iteration of this placement
history reads to produce the widths of the terminal arcs `W` and the local data at the terminal
positions `X`: the shrinking rows of the row halo and the refresh indices of the read regions of
every block. It depends only on the placement history. -/
def haloBits : {k n : ℕ} → {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)} →
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r} →
    VertexIteration T r k L F → (Wd : ℕ) →
    Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r) →
    Set (Fin (T.outputBases k n) × BitString r) →
    Set (Fin (guessBitCharge T growth r k n Wd))
  | _, _, _, _, .nil _, _, _, _ => ∅
  | k + 1, n, _, _, .cons block rest, Wd, W, X =>
    Fin.castAdd (guessBitCharge T growth r k (T.nextBases n) (growth * (Wd + 1))) ''
        (finProdFinEquiv ''
          (blockWords e block (rest.need W X) {y | rest.place y ∈ X} ×ˢ Set.univ)) ∪
      Fin.natAdd (headWords T (T.inputLanes r k) n * stageBits growth Wd) ''
        haloBits rest (growth * (Wd + 1)) W X

/-- **The number of halo bits.** At most `8 + 2 ^ port * |D|` words per row and region read,
each of at most `stageBits growth Wd + k * ⌈log₂ (growth + 1)⌉` bits. -/
private theorem ncard_haloBits_le : ∀ {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
    (history : VertexIteration T r k L F) (Wd : ℕ)
    (W : Set (Arc (T.outputBases k n) (2 ^ T.degrees.headD T.port) r))
    (X : Set (Fin (T.outputBases k n) × BitString r)),
    (history.haloBits e growth Wd W X).ncard ≤ (8 + 2 ^ T.port * Fintype.card D) *
      history.readCount W X * (stageBits growth Wd + k * Nat.clog 2 (growth + 1))
  | _, _, _, _, .nil _, _, _, _ => by simp [haloBits]
  | k + 1, _, _, _, .cons block rest, Wd, W, X => by
    have hb : (finProdFinEquiv '' (blockWords e block (rest.need W X) {y | rest.place y ∈ X} ×ˢ
        (Set.univ : Set (Fin (stageBits growth Wd))))).ncard ≤
        (8 + 2 ^ T.port * Fintype.card D) *
          block.readCount (rest.need W X) {y | rest.place y ∈ X} * stageBits growth Wd := by
      refine (Set.ncard_image_le).trans ?_
      rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact Nat.mul_le_mul_right _ (ncard_blockWords_le e block _ _)
    have hr := ncard_haloBits_le rest (growth * (Wd + 1)) W X
    change Set.ncard (_ ∪ _) ≤ (8 + 2 ^ T.port * Fintype.card D) *
      (block.readCount (rest.need W X) {y | rest.place y ∈ X} + rest.readCount W X) * _
    conv_rhs => rw [Nat.mul_add (8 + 2 ^ T.port * Fintype.card D), Nat.add_mul]
    refine (Set.ncard_union_le _ _).trans (Nat.add_le_add
      ((Set.ncard_image_le).trans (hb.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))))
      ((Set.ncard_image_le).trans (hr.trans (Nat.mul_le_mul_left _ ?_))))
    rw [Nat.succ_mul k, Nat.add_comm (k * _), ← Nat.add_assoc]
    exact Nat.add_le_add_right (stageBits_next growth Wd) _

/-- **The halo guess bits of a terminal position**, as a finite set of positions of the charged
binary guess tape of initial word width `Wd`. -/
noncomputable def haloGuessBits {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
    (history : VertexIteration T r k L F) (Wd : ℕ) (x : Fin (T.outputBases k n) × BitString r) :
    Finset (Fin (guessBitCharge T growth r k n Wd)) :=
  (Set.toFinite (history.haloBits e growth Wd ∅ {x})).toFinset

/-- The halo guess bits of `x` are the halo bits of the terminal position `x` alone. -/
theorem mem_haloGuessBits {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
    (history : VertexIteration T r k L F) (Wd : ℕ) (x : Fin (T.outputBases k n) × BitString r)
    (i : Fin (guessBitCharge T growth r k n Wd)) :
    i ∈ history.haloGuessBits e growth Wd x ↔ i ∈ history.haloBits e growth Wd ∅ {x} :=
  Set.Finite.mem_toFinset _

/-- **The halo guess bits depend only on the layout bits.** Two placement histories from the
same level with the same layout bits have the same halo guess bits. -/
theorem haloGuessBits_eq_of_layouts {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F₁ F₂ : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
    (h₁ : VertexIteration T r k L F₁) (h₂ : VertexIteration T r k L F₂)
    (hl : h₁.layouts = h₂.layouts) (Wd : ℕ) (x : Fin (T.outputBases k n) × BitString r) :
    h₁.haloGuessBits e growth Wd x = h₂.haloGuessBits e growth Wd x := by
  obtain ⟨rfl, ⟨⟩⟩ := eq_of_layouts h₁ h₂ hl
  rfl

/-- **The size of the halo guess bits.** A terminal position reads at most
`k * blockRowFactor * iterationFactor ^ k` rows and regions, each in at most
`8 + 2 ^ port * |D|` words of at most `stageBits growth Wd + k * ⌈log₂ (growth + 1)⌉` bits. -/
theorem card_haloGuessBits_le {k n : ℕ}
    {L : Level n (2 ^ T.degrees.headD T.port) (T.inputLanes r k)}
    {F : Level (T.outputBases k n) (2 ^ T.degrees.headD T.port) r}
    (history : VertexIteration T r k L F) (Wd : ℕ) (x : Fin (T.outputBases k n) × BitString r) :
    (history.haloGuessBits e growth Wd x).card ≤
      k * blockRowFactor T.port T.degrees * T.iterationFactor ^ k *
        (8 + 2 ^ T.port * Fintype.card D) *
          (stageBits growth Wd + k * Nat.clog 2 (growth + 1)) := by
  rw [haloGuessBits, ← Set.ncard_eq_toFinset_card]
  refine (history.ncard_haloBits_le e growth Wd ∅ {x}).trans ?_
  have hr := history.readCount_le ∅ {x}
  rw [Set.ncard_empty, Set.ncard_singleton, Nat.zero_add, Nat.mul_one] at hr
  calc _ ≤ (8 + 2 ^ T.port * Fintype.card D) *
        (k * blockRowFactor T.port T.degrees * T.iterationFactor ^ k) *
          (stageBits growth Wd + k * Nat.clog 2 (growth + 1)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)
    _ = _ := by ring

end BlockTables.VertexIteration

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
