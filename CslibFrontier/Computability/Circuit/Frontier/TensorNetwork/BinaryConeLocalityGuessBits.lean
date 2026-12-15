/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryConeLocalityHaloSize
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationGuessBits

/-!
# The guess bits read by the halo of a terminal position

A selected iteration reads, at each block, the shrinking rows of its row halo and the refresh
indices of its read regions. In the charged binary guess tape each of these words occupies a
fixed run of bits at the public word width of its block. Collecting them gives the halo guess
bits of a terminal position: a set of tape positions that depends only on the placement history,
hence only on the layout bits.

Two summands with the same layout bits, decoded from guess tapes that agree on the halo guess
bits of a terminal position, have terminal networks that agree at that position. The number of
halo guess bits is at most `k * blockRowFactor * iterationFactor ^ k` words of at most
`8 + 2 ^ port * |D|` fields of `stageBits T Wd + k * growthBits T` bits each, through `k` blocks.

## Main results

* `VertexIteration.haloAgree_of_bits`: agreement on the halo bits gives `HaloAgree`.
* `VertexIteration.agreeAt_of_decoded`: decoded summands with equal layouts and equal halo
  restrictions have terminal networks that agree at the position.
* `VertexIteration.haloGuessBits_eq_of_layouts`: the halo bits depend only on the layouts.
* `VertexIteration.card_haloGuessBits_le`: the size bound.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry

namespace ShrinkVertexHistory

variable {port suffix : ℕ}

/-- **Rows read from a shrinking tape.** The descriptor rows, at all levels, whose payload a
selected summand reads for the terminal arcs `W` and positions `X`. -/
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

/-- The row halo has at most as many rows as are counted by `rowCount`. -/
theorem ncard_rows_le : ∀ {js : List ℕ} {n : ℕ}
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

namespace NativeOwnerSchedule.SelectedShrinks

variable {K : Type} [Field K] {S : ShrinkGrid K} {port suffix : ℕ}

/-- **Equal words on the row halo give agreement on the row halo.** -/
theorem RowsAgree.of_rows {js : List ℕ} {n : ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {hist : ShrinkVertexHistory port suffix js A C} {N N' : A.Network K} {M M' : C.Network K}
    {words words' : PayloadTape (guessRows port suffix js n)}
    (sh : SelectedShrinks S port suffix hist N M words)
    (sh' : SelectedShrinks S port suffix hist N' M' words')
    (W : Set (Arc (beforeRefresh js n) (2 ^ port) (port + suffix)))
    (X : Set (Fin (beforeRefresh js n) × BitString (port + suffix)))
    (h : ∀ i ∈ hist.rows W X, words i = words' i) : sh.RowsAgree sh' W X := by
  induction sh with
  | nil N words =>
    cases sh'
    exact .nil _ _ _ _ W X
  | cons term order layout grid stored later ih =>
    cases sh' with
    | cons term' order' layout' grid' stored' later' =>
      refine .cons (fun m hm => h _ (Or.inl ⟨_, ⟨m, hm, rfl⟩, rfl⟩))
        (ih later' W X fun i hi => h _ (Or.inr ⟨i, hi, rfl⟩))

end NativeOwnerSchedule.SelectedShrinks

namespace PlacementTable.NativeBlock

open BlockTables NativeOwnerSchedule

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D}
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D))

/-- The word of a block tape that holds column `c` of shrinking row `i`. -/
def shrinkWord (r n : ℕ) (i : Fin (guessRows T.port r T.degrees n)) (c : Fin 8) :
    Fin (headWords T r n) :=
  Fin.castAdd (beforeRefresh T.degrees n * 2 ^ r * (2 ^ T.port * Fintype.card D))
    (finProdFinEquiv
      (finCongr (congrArg (fun js => guessRows T.port r js n) (degrees_cons v)) i, c))

/-- The word of a block tape that holds the raw refresh index of region `y` at port `a` and
label `d`. -/
def refreshWord (r n : ℕ) (y : Fin (beforeRefresh T.degrees n) × BitString r)
    (a : Fin (2 ^ T.port)) (d : D) : Fin (headWords T r n) :=
  Fin.natAdd (guessRows T.port r ((T.degrees.headD T.port) :: T.degrees.tail) n * 8)
    (finProdFinEquiv (finProdFinEquiv (y.1, BitString.equivFin r y.2), finProdFinEquiv (a, e d)))

theorem visitOrder_shrinkWord {r n : ℕ} (w : T.SelectionTape n r)
    (i : Fin (guessRows T.port r T.degrees n)) (c : Fin 8) :
    visitOrder v e r n w (shrinkWord v r n i c) = w.1 i c := by
  change Fin.append (matrixWords _ (Equiv.refl (Fin 8)) w.1)
    (rawIndexWords e (beforeRefresh T.degrees n) r T.port w.2) (Fin.castAdd _ _) = _
  rw [Fin.append_left]
  simp [matrixWords]

theorem visitOrder_refreshWord {r n : ℕ} (w : T.SelectionTape n r)
    (y : Fin (beforeRefresh T.degrees n) × BitString r) (a : Fin (2 ^ T.port)) (d : D) :
    visitOrder v e r n w (refreshWord e r n y a d) = w.2 y (a, d) := by
  change Fin.append (matrixWords _ (Equiv.refl (Fin 8)) w.1)
    (rawIndexWords e (beforeRefresh T.degrees n) r T.port w.2) (Fin.natAdd _ _) = _
  rw [Fin.append_right, rawIndexWords_read]

/-- **Words read by a block.** The columns of the shrinking rows on the row halo and the raw
refresh indices of the read regions, for the arcs `W` and positions `X` after the block. -/
def blockWords {r n : ℕ} {L : Level n T.degree (laneBits T.port r T.degrees)}
    {F : Level (T.nextBases n) T.degree r}
    (place : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L F)
    (W : Set (Arc (T.nextBases n) T.degree r)) (X : Set (Fin (T.nextBases n) × BitString r)) :
    Set (Fin (headWords T r n)) :=
  (fun p : Fin (guessRows T.port r T.degrees n) × Fin 8 => shrinkWord v r n p.1 p.2) ''
      (place.shrinking.rows (place.midArcs W X) (place.midPositions X) ×ˢ Set.univ) ∪
    (fun q : (Fin (beforeRefresh T.degrees n) × BitString r) × Fin (2 ^ T.port) × D =>
      refreshWord e r n q.1 q.2.1 q.2.2) '' (place.regions W X ×ˢ Set.univ)

/-- **Bits read by a block.** Every bit of every word read by the block, at the public word
width `stageBits T Wd`. -/
def blockBitSet (Wd : ℕ) {r n : ℕ} {L : Level n T.degree (laneBits T.port r T.degrees)}
    {F : Level (T.nextBases n) T.degree r}
    (place : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L F)
    (W : Set (Arc (T.nextBases n) T.degree r)) (X : Set (Fin (T.nextBases n) × BitString r)) :
    Set (Fin (headWords T r n * stageBits T Wd)) :=
  finProdFinEquiv '' (blockWords v e place W X ×ˢ Set.univ)

/-- **Words read by a block, counted.** At most eight words per row of the row halo and one word
per port and label of each read region. -/
theorem ncard_blockWords_le {r n : ℕ} {L : Level n T.degree (laneBits T.port r T.degrees)}
    {F : Level (T.nextBases n) T.degree r}
    (place : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L F)
    (W : Set (Arc (T.nextBases n) T.degree r)) (X : Set (Fin (T.nextBases n) × BitString r)) :
    (blockWords v e place W X).ncard ≤ (8 + 2 ^ T.port * Fintype.card D) * place.readCount W X := by
  have h₁ := (Set.ncard_image_le (f := fun p : Fin (guessRows T.port r T.degrees n) × Fin 8 =>
      shrinkWord v r n p.1 p.2)
    (s := place.shrinking.rows (place.midArcs W X) (place.midPositions X) ×ˢ Set.univ)).trans
    (le_of_eq (by rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]))
  have h₂ := (Set.ncard_image_le (f := fun q : (Fin (beforeRefresh T.degrees n) × BitString r) ×
      Fin (2 ^ T.port) × D => refreshWord e r n q.1 q.2.1 q.2.2)
    (s := place.regions W X ×ˢ Set.univ)).trans
    (le_of_eq (by rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin]))
  have hr := place.shrinking.ncard_rows_le (place.midArcs W X) (place.midPositions X)
  refine (Set.ncard_union_le _ _).trans ((Nat.add_le_add h₁ h₂).trans ?_)
  unfold BlockVertexHistory.readCount
  generalize 2 ^ T.port * Fintype.card D = P
  have := Nat.mul_le_mul_right 8 hr
  nlinarith

/-- **Bits read by a block, counted.** -/
theorem ncard_blockBitSet_le (Wd : ℕ) {r n : ℕ}
    {L : Level n T.degree (laneBits T.port r T.degrees)} {F : Level (T.nextBases n) T.degree r}
    (place : BlockVertexHistory T.graph v.portOrder v.loopless T.slots T.degrees L F)
    (W : Set (Arc (T.nextBases n) T.degree r)) (X : Set (Fin (T.nextBases n) × BitString r)) :
    (blockBitSet v e Wd place W X).ncard ≤ (blockWords v e place W X).ncard * stageBits T Wd :=
  (Set.ncard_image_le).trans (le_of_eq (by
    rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]))

/-- A decoded block word depends only on its own bits. -/
theorem visitOrder_blockBits_congr {r n Wd : ℕ}
    {b b' : BitString (headWords T r n * stageBits T Wd)} {i : Fin (headWords T r n)}
    (h : ∀ j, b (finProdFinEquiv (i, j)) = b' (finProdFinEquiv (i, j))) :
    visitOrder v e r n ((blockBits v e r n Wd).symm b).val i =
      visitOrder v e r n ((blockBits v e r n Wd).symm b').val i := by
  have key (c : BitString (headWords T r n * stageBits T Wd)) :
      visitOrder v e r n ((blockBits v e r n Wd).symm c).val i =
        (BitString.equivFin _ fun j => c (finProdFinEquiv (i, j))).val := by
    simp [blockBits, SelectionDecoder.bitFields, Equiv.subtypeEquivOfSubtype,
      Equiv.subtypeEquiv]
    rfl
  rw [key, key]
  exact congrArg (fun f => (BitString.equivFin _ f).val) (funext h)

/-- The first block of a decoded iteration tape is decoded from the first bits. -/
theorem iterationBits_symm_fst {r k n Wd : ℕ} (t : BitString (guessBitCharge T r (k + 1) n Wd)) :
    ((iterationBits v e r (k + 1) n Wd).symm t).val.1 =
      ((blockBits v e (T.inputLanes r k) n Wd).symm fun i => t (Fin.castAdd _ i)).val := rfl

/-- The remaining blocks of a decoded iteration tape are decoded from the remaining bits. -/
theorem iterationBits_symm_snd {r k n Wd : ℕ} (t : BitString (guessBitCharge T r (k + 1) n Wd)) :
    ((iterationBits v e r (k + 1) n Wd).symm t).val.2 =
      ((iterationBits v e r k (T.nextBases n) (T.fieldGrowth * (Wd + 1))).symm
        fun i => t (Fin.natAdd _ i)).val := rfl

end PlacementTable.NativeBlock

namespace BlockTables.VertexIteration

open PlacementTable.NativeBlock NativeOwnerSchedule

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D}
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r : ℕ}

/-- **The guess bits read by the halo.** The positions, in the charged binary guess tape of
initial word width `Wd`, of every bit of every word that a selected iteration of this placement
history reads to produce the widths of the terminal arcs `W` and the local data at the terminal
positions `X`: the shrinking rows of the row halo and the refresh indices of the read regions of
every block. It depends only on the placement history. -/
def haloBits : {k n : ℕ} → {L : Level n T.degree (T.inputLanes r k)} →
    {F : Level (T.outputBases k n) T.degree r} → VertexIteration T r k L F → (Wd : ℕ) →
    Set (Arc (T.outputBases k n) T.degree r) → Set (Fin (T.outputBases k n) × BitString r) →
    Set (Fin (guessBitCharge T r k n Wd))
  | _, _, _, _, .nil _, _, _, _ => ∅
  | k + 1, n, _, _, .cons block rest, Wd, W, X =>
    Fin.castAdd (guessBitCharge T r k (T.nextBases n) (T.fieldGrowth * (Wd + 1))) ''
        blockBitSet v e Wd block (rest.need W X) {y | rest.place y ∈ X} ∪
      Fin.natAdd (headWords T (T.inputLanes r k) n * stageBits T Wd) ''
        haloBits rest (T.fieldGrowth * (Wd + 1)) W X

/-- **The number of halo bits.** At most `8 + 2 ^ port * |D|` words per row and region read, each
of at most `stageBits T Wd + k * growthBits T` bits. -/
theorem ncard_haloBits_le : ∀ {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F) (Wd : ℕ)
    (W : Set (Arc (T.outputBases k n) T.degree r))
    (X : Set (Fin (T.outputBases k n) × BitString r)),
    (history.haloBits v e Wd W X).ncard ≤ (8 + 2 ^ T.port * Fintype.card D) *
      history.readCount W X * (stageBits T Wd + k * growthBits T)
  | _, _, _, _, .nil _, _, _, _ => by simp [haloBits]
  | k + 1, _, _, _, .cons block rest, Wd, W, X => by
    have hb := (ncard_blockBitSet_le v e Wd block (rest.need W X) {y | rest.place y ∈ X}).trans
      (Nat.mul_le_mul_right _ (ncard_blockWords_le v e block _ _))
    have hr := ncard_haloBits_le rest (T.fieldGrowth * (Wd + 1)) W X
    have hs := stageBits_next T Wd
    change Set.ncard (_ ∪ _) ≤ (8 + 2 ^ T.port * Fintype.card D) *
      (block.readCount (rest.need W X) {y | rest.place y ∈ X} + rest.readCount W X) * _
    set c := 8 + 2 ^ T.port * Fintype.card D
    set a := block.readCount (rest.need W X) {y | rest.place y ∈ X}
    set b := rest.readCount W X
    set g := growthBits T
    set s := stageBits T Wd
    calc _ ≤ c * a * s + c * b * (stageBits T (T.fieldGrowth * (Wd + 1)) + k * g) :=
          (Set.ncard_union_le _ _).trans (Nat.add_le_add ((Set.ncard_image_le).trans hb)
            ((Set.ncard_image_le).trans hr))
      _ ≤ c * a * (s + (k + 1) * g) + c * b * (s + g + k * g) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
            (Nat.mul_le_mul_left _ (Nat.add_le_add_right hs _))
      _ = c * (a + b) * (s + (k + 1) * g) := by ring

/-- **Agreement on the halo bits gives agreement on the halo.** Two selections of one placement
history, on the decoded words of two charged binary guess tapes that agree on the halo bits of
`W` and `X`, agree on the halo of `W` and `X`. -/
theorem haloAgree_of_bits {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} {history : VertexIteration T r k L F}
    {N N' : L.Network K} {M M' : F.Network K} {tape tape' : T.IterationTape r k n}
    (sel : SelectedBlocks v r history N M tape) (sel' : SelectedBlocks v r history N' M' tape')
    {Wd : ℕ} {t t' : BitString (guessBitCharge T r k n Wd)}
    (ht : tape = ((iterationBits v e r k n Wd).symm t).val)
    (ht' : tape' = ((iterationBits v e r k n Wd).symm t').val)
    (W : Set (Arc (T.outputBases k n) T.degree r))
    (X : Set (Fin (T.outputBases k n) × BitString r))
    (h : ∀ i ∈ history.haloBits v e Wd W X, t i = t' i) :
    SelectedBlocks.HaloAgree sel sel' W X := by
  induction sel generalizing Wd with
  | nil N tape =>
    cases sel'
    exact .nil _ _ _ _ W X
  | @cons k n L A F block rest input mid output tape choice words shrinking later ih =>
    cases sel' with
    | cons choice' words' shrinking' later' =>
    subst ht ht'
    have word (i) (hi : i ∈ blockWords v e block (rest.need W X) {y | rest.place y ∈ X}) :
        visitOrder v e _ n ((iterationBits v e r (k + 1) n Wd).symm t).val.1 i =
          visitOrder v e _ n ((iterationBits v e r (k + 1) n Wd).symm t').val.1 i := by
      rw [iterationBits_symm_fst, iterationBits_symm_fst]
      exact visitOrder_blockBits_congr v e fun j =>
        h _ (Or.inl ⟨_, ⟨(i, j), ⟨hi, Set.mem_univ _⟩, rfl⟩, rfl⟩)
    refine .cons ?_ ?_ (ih later' (iterationBits_symm_snd v e t) (iterationBits_symm_snd v e t')
      W X fun i hi => h _ (Or.inr ⟨i, hi, rfl⟩))
    · refine SelectedShrinks.RowsAgree.of_rows shrinking shrinking' _ _ fun i hi =>
        funext fun c => ?_
      have hc := word _ (Or.inl ⟨(i, c), ⟨hi, Set.mem_univ _⟩, rfl⟩)
      rw [visitOrder_shrinkWord, visitOrder_shrinkWord, ← words, ← words'] at hc
      exact hc
    · intro y hy
      funext ⟨a, d⟩
      have hc := word _ (Or.inr ⟨(y, a, d), ⟨hy, Set.mem_univ _⟩, rfl⟩)
      rwa [visitOrder_refreshWord, visitOrder_refreshWord] at hc

/-- **Selections on halo-equal guess tapes agree locally.** Two selections of one placement
history that follow the fixed grid, on the decoded words of two charged guess tapes that agree on
the halo bits of a terminal position `x`, agree locally at `x`. -/
theorem agree_of_bits {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} {history : VertexIteration T r k L F}
    {N : L.Network K} {M M' : F.Network K} {Wd : ℕ}
    {t t' : BitString (guessBitCharge T r k n Wd)}
    (sel : SelectedBlocks v r history N M ((iterationBits v e r k n Wd).symm t).val)
    (sel' : SelectedBlocks v r history N M' ((iterationBits v e r k n Wd).symm t').val)
    (hg : sel.AllFollowGrid) (hg' : sel'.AllFollowGrid) (x : Fin (T.outputBases k n) × BitString r)
    (h : ∀ i ∈ history.haloBits v e Wd ∅ {x}, t i = t' i) : SelectedBlocks.Agree sel sel' x :=
  ((haloAgree_of_bits v e sel sel' rfl rfl ∅ {x} h).agree hg hg' fun _ _ => rfl).1 x rfl

/-- **The terminal tensor reads only the halo bits.** Two summands of one placement history,
matched with fixed-grid certificates to the decoded words of two charged guess tapes that agree on
the halo bits of a terminal position `x`, have terminal networks that agree at `x`. -/
theorem agreeAt_of_bits {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} {history : VertexIteration T r k L F}
    {N : L.Network K} {M M' : F.Network K} {Wd : ℕ}
    {t t' : BitString (guessBitCharge T r k n Wd)}
    (m : history.MatchesGridWords T v N M ((iterationBits v e r k n Wd).symm t).val)
    (m' : history.MatchesGridWords T v N M' ((iterationBits v e r k n Wd).symm t').val)
    (x : Fin (T.outputBases k n) × BitString r)
    (h : ∀ i ∈ history.haloBits v e Wd ∅ {x}, t i = t' i) : M.AgreeAt M' x := by
  obtain ⟨sel, hg⟩ := SelectedBlocks.of_gridWords m
  obtain ⟨sel', hg'⟩ := SelectedBlocks.of_gridWords m'
  exact (haloAgree_of_bits v e sel sel' rfl rfl ∅ {x} h).agreeAt_of_input hg hg'

/-- **The halo guess bits of a terminal position**, as a finite set of positions of the charged
binary guess tape of initial word width `Wd`. -/
noncomputable def haloGuessBits {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) : Finset (Fin (guessBitCharge T r k n Wd)) :=
  (Set.toFinite (history.haloBits v e Wd ∅ {x})).toFinset

/-- The number of halo guess bits of a terminal position. -/
noncomputable abbrev haloLength {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) : ℕ :=
  (history.haloGuessBits v e Wd x).card

/-- **The halo guess bits in increasing order.** A job reads the guess tape `t` of a terminal
position `x` through `t ∘ haloEmbedding`. -/
noncomputable def haloEmbedding {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) :
    Fin (history.haloLength v e Wd x) ↪o Fin (guessBitCharge T r k n Wd) :=
  (history.haloGuessBits v e Wd x).orderEmbOfFin rfl

theorem mem_haloGuessBits {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) (i : Fin (guessBitCharge T r k n Wd)) :
    i ∈ history.haloGuessBits v e Wd x ↔ i ∈ history.haloBits v e Wd ∅ {x} :=
  Set.Finite.mem_toFinset _

/-- Two guess tapes have the same halo restriction exactly when they agree on the halo bits. -/
theorem comp_haloEmbedding_eq_iff {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) (t t' : BitString (guessBitCharge T r k n Wd)) :
    t ∘ history.haloEmbedding v e Wd x = t' ∘ history.haloEmbedding v e Wd x ↔
      ∀ i ∈ history.haloBits v e Wd ∅ {x}, t i = t' i := by
  refine ⟨fun h i hi => ?_, fun h => funext fun j => h _ ?_⟩
  · have hr : i ∈ Set.range (history.haloEmbedding v e Wd x) := by
      rw [haloEmbedding, Finset.range_orderEmbOfFin]
      exact (history.mem_haloGuessBits v e Wd x i).mpr hi
    obtain ⟨j, rfl⟩ := hr
    exact congrFun h j
  · exact (history.mem_haloGuessBits v e Wd x _).mp (Finset.orderEmbOfFin_mem _ _ j)

/-- **The halo guess bits depend only on the layout bits.** -/
theorem haloGuessBits_eq_of_layouts {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F₁ F₂ : Level (T.outputBases k n) T.degree r} (h₁ : VertexIteration T r k L F₁)
    (h₂ : VertexIteration T r k L F₂) (hl : h₁.layouts = h₂.layouts) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) :
    h₁.haloGuessBits v e Wd x = h₂.haloGuessBits v e Wd x := by
  obtain ⟨rfl, same⟩ := eq_of_layouts h₁ h₂ hl
  cases eq_of_heq same
  rfl

/-- **Locality across summands.** Two summands from one input network whose placement
histories have the same layout bits, matched with fixed-grid certificates to the decoded words of
two charged guess tapes with the same halo restriction at a terminal position `x`, reach the same
terminal level, and their terminal networks agree at `x`. -/
theorem agreeAt_of_haloEmbedding {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F₁ F₂ : Level (T.outputBases k n) T.degree r} {h₁ : VertexIteration T r k L F₁}
    {h₂ : VertexIteration T r k L F₂} {N : L.Network K} {M₁ : F₁.Network K}
    {M₂ : F₂.Network K} {Wd : ℕ} {t₁ t₂ : BitString (guessBitCharge T r k n Wd)}
    (m₁ : h₁.MatchesGridWords T v N M₁ ((iterationBits v e r k n Wd).symm t₁).val)
    (m₂ : h₂.MatchesGridWords T v N M₂ ((iterationBits v e r k n Wd).symm t₂).val)
    (hl : h₁.layouts = h₂.layouts) (x : Fin (T.outputBases k n) × BitString r)
    (h : t₁ ∘ h₁.haloEmbedding v e Wd x = t₂ ∘ h₁.haloEmbedding v e Wd x) :
    F₁ = F₂ ∧ ∀ M : F₂.Network K, HEq M M₁ → M.AgreeAt M₂ x := by
  obtain ⟨rfl, same⟩ := eq_of_layouts h₁ h₂ hl
  cases eq_of_heq same
  refine ⟨rfl, fun M hM => ?_⟩
  cases hM
  exact agreeAt_of_bits v e m₁ m₂ x ((h₁.comp_haloEmbedding_eq_iff v e Wd x t₁ t₂).mp h)

/-- **Locality of decoded summands.** In a weighted family whose summands carry fixed-grid
certificates, two charged guess tapes decoding to summands `j` and `j'` with the same layout
bits and with the same halo restriction at a terminal position `x` give terminal networks that
agree at `x`. -/
theorem agreeAt_of_decoded {k n Wd : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {N : L.Network K} {I : Type} {F : I → Level (T.outputBases k n) T.degree r}
    {M : (i : I) → (F i).Network K} {paths : (i : I) → VertexIteration T r k L (F i)}
    {dec : SelectionDecoder (T.IterationTape r k n) I}
    (fixed : ∀ i, (paths i).MatchesGridWords T v N (M i) (dec.write i))
    (bound : ∀ i, TapeFits v e r k n Wd (dec.write i))
    {t t' : BitString (guessBitCharge T r k n Wd)} {j j' : I}
    (hj : (chargedDecoder v e dec bound).read t = some j)
    (hj' : (chargedDecoder v e dec bound).read t' = some j')
    (hl : (paths j).layouts = (paths j').layouts) (x : Fin (T.outputBases k n) × BitString r)
    (h : t ∘ (paths j).haloEmbedding v e Wd x = t' ∘ (paths j).haloEmbedding v e Wd x) :
    F j = F j' ∧ ∀ M₀ : (F j').Network K, HEq M₀ (M j) → M₀.AgreeAt (M j') x := by
  have m := fixed j
  have m' := fixed j'
  rw [dec.write_read _ _ hj] at m
  rw [dec.write_read _ _ hj'] at m'
  exact agreeAt_of_haloEmbedding v e m m' hl x h

/-- **The size of the halo guess bits.** A terminal position reads at most
`k * blockRowFactor * iterationFactor ^ k` words of the guess tape, each in at most
`8 + 2 ^ port * |D|` fields of at most `stageBits T Wd + k * growthBits T` bits. -/
theorem card_haloGuessBits_le {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
    {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) :
    (history.haloGuessBits v e Wd x).card ≤
      k * blockRowFactor T.port T.degrees * T.iterationFactor ^ k *
        (8 + 2 ^ T.port * Fintype.card D) * (stageBits T Wd + k * growthBits T) := by
  rw [haloGuessBits, ← Set.ncard_eq_toFinset_card]
  refine (history.ncard_haloBits_le v e Wd ∅ {x}).trans ?_
  have hr := history.readCount_le ∅ {x}
  rw [Set.ncard_empty, Set.ncard_singleton, Nat.zero_add, Nat.mul_one] at hr
  calc _ ≤ (8 + 2 ^ T.port * Fintype.card D) *
        (k * blockRowFactor T.port T.degrees * T.iterationFactor ^ k) *
          (stageBits T Wd + k * growthBits T) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr)
    _ = _ := by ring

end BlockTables.VertexIteration

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
