/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftIteration
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeWords
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionDecoder

/-!
# Translating the private tapes of an iteration by a terminal lane

Translating a terminal lane by `s` translates the lane of every block, and so permutes the words
of the private tapes without changing any of them.

* A shrinking row is indexed by a bundle number and a motif index. The translation moves the
  bundle (`ShrinkVertexStep.rowShift`), and so the motif of the row
  (`ShrinkVertexStep.motifAt_rowShift`). Every stage of a shrinking tape moves its own rows
  (`rowsPerm`, `shrinkRowsShift`).
* A refresh word is indexed by a region; the translation moves the region.

`BlockTables.selectionShift` translates the two tapes of one block and `BlockTables.tapeShift`
the tapes of an iteration, block after block. Lanes are bit strings with exclusive or, so every
translation is an involution (`BlockTables.tapeShift_involutive`).

In the charged binary guess tape every word occupies a run of bits. The translation of the tapes
is a permutation of these runs (`PlacementTable.NativeBlock.bitShift`): decoding a guess tape
read through it gives the translated decoded tape
(`PlacementTable.NativeBlock.iterationBits_symm_bitShift`).

## Main definitions

* `ShrinkVertexStep.rowShift`, `rowsPerm`, `shrinkRowsShift`: the translation of shrinking rows.
* `BlockTables.selectionShift`, `BlockTables.tapeShift`: the translation of private tapes.
* `PlacementTable.NativeBlock.wordShift`, `PlacementTable.NativeBlock.bitShift`: the translation
  as permutations of the words of a block and of the bits of a charged guess tape.

## Main results

* `ShrinkVertexStep.motifAt_rowShift`: the motif of a translated row.
* `BlockTables.tapeShift_involutive`: translating twice gives the tape back.
* `PlacementTable.NativeBlock.iterationBits_symm_bitShift`: the bits of the translated tape.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Geometry

/-! ### Lanes are involutive -/

theorem bitString_add_self {r : ℕ} (t : BitString r) : t + t = 0 :=
  funext fun i => by
    change t i + t i = false
    generalize t i = b
    cases b <;> rfl

theorem shiftNum_shiftNum_self {α : Type} {r : ℕ} (t : BitString r) (v : α × BitString r) :
    shiftNum t (shiftNum t v) = v := by
  obtain ⟨a, g⟩ := v
  simp [shiftNum, add_assoc]

theorem shiftDart_shiftDart_self {X T : Type} {d r : ℕ} (t : BitString r)
    (e : Dart X T (BitString r) d) : shiftDart t (shiftDart t e) = e := by
  rw [shiftDart_shiftDart, bitString_add_self]
  obtain ⟨a, mask, h, k, g⟩ := e
  simp [shiftDart]

/-- Translation of the lane of a numbered position or arc, as a permutation. -/
def lanePerm (α : Type) {r : ℕ} (t : BitString r) : Equiv.Perm (α × BitString r) where
  toFun := shiftNum t
  invFun := shiftNum t
  left_inv := shiftNum_shiftNum_self t
  right_inv := shiftNum_shiftNum_self t

namespace ShrinkVertexStep

/-! ### Shrinking rows -/

/-- Translation of the remaining lane of a bundle, as a permutation. -/
def bundlePerm (n j r : ℕ) (t : BitString r) :
    Equiv.Perm (Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) where
  toFun := shiftBundle t
  invFun := shiftBundle (-t)
  left_inv := shiftBundle_neg t
  right_inv := shiftBundle_neg' t

/-- Translation of the remaining lane of a bundle, on bundle numbers. -/
def bundleShift (n j r : ℕ) (t : BitString r) : Equiv.Perm (Fin (bundleCount n j r)) :=
  ((bundleNumber n j r).symm.trans (bundlePerm n j r t)).trans (bundleNumber n j r)

/-- **Translation of a shrinking row**: the row of the translated bundle, at the same motif
index. It does not depend on the geometry. -/
def rowShift (n j r Q : ℕ) (t : BitString r) : Equiv.Perm (Fin (bundleCount n j r * Q)) :=
  (finProdFinEquiv.symm.trans ((bundleShift n j r t).prodCongr (Equiv.refl _))).trans
    finProdFinEquiv

theorem shiftBundle_shiftBundle_self {n j r : ℕ} (t : BitString r)
    (b : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j)) :
    shiftBundle t (shiftBundle t b) = b := by
  obtain ⟨a, k, g⟩ := b
  simp [shiftBundle, add_assoc]

theorem bundleShift_bundleShift (n j r : ℕ) (t : BitString r) (b : Fin (bundleCount n j r)) :
    bundleShift n j r t (bundleShift n j r t b) = b := by
  simp [bundleShift, bundlePerm, shiftBundle_shiftBundle_self]

theorem rowShift_rowShift (n j r Q : ℕ) (t : BitString r) (i : Fin (bundleCount n j r * Q)) :
    rowShift n j r Q t (rowShift n j r Q t i) = i := by
  simp only [rowShift, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply, bundleShift_bundleShift, Equiv.refl_apply, Prod.mk.eta,
    Equiv.apply_symm_apply]

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The translated motif of a motif of the relative bundle order. -/
theorem shiftMotif_motifOrder (t : BitString r)
    (p : Bundle (Fin n) (Fin (tagBits (2 ^ j)) → ZMod 2) (BitString r) (2 ^ j) ×
      Fin (3 * quarter (2 ^ j))) :
    step.geometry.shiftMotif t ((relativeBundleOrder step.geometry).motifOrder p) =
      (relativeBundleOrder step.geometry).motifOrder (shiftBundle t p.1, p.2) := by
  apply (relativeBundleOrder step.geometry).motifOrder.symm.injective
  rw [motifOrder_laneShift _ step.commute, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- **The motif of a translated row** is the translated motif of the row. -/
theorem motifAt_rowShift (t : BitString r)
    (i : Fin (bundleCount n j r * (3 * quarter (2 ^ j)))) :
    step.motifAt (rowShift n j r (3 * quarter (2 ^ j)) t i) =
      step.geometry.shiftMotif t (step.motifAt i) := by
  simp only [motifAt, rowShift, bundleShift, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.symm_apply_apply, Equiv.refl_apply]
  rw [shiftMotif_motifOrder]
  rfl

theorem motifAt_symm_shiftMotif (t : BitString r) (m : step.geometry.Motif) :
    step.motifAt.symm (step.geometry.shiftMotif t m) =
      rowShift n j r (3 * quarter (2 ^ j)) t (step.motifAt.symm m) := by
  rw [Equiv.symm_apply_eq, motifAt_rowShift, Equiv.apply_symm_apply]

end ShrinkVertexStep

/-! ### Permutations of a sum -/

/-- Two permutations side by side, on a sum of two intervals. -/
def sumPerm {a b : ℕ} (P : Equiv.Perm (Fin a)) (Q : Equiv.Perm (Fin b)) :
    Equiv.Perm (Fin (a + b)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr P Q)).trans finSumFinEquiv

theorem sumPerm_castAdd {a b : ℕ} (P : Equiv.Perm (Fin a)) (Q : Equiv.Perm (Fin b)) (i : Fin a) :
    sumPerm P Q (Fin.castAdd b i) = Fin.castAdd b (P i) := by
  simp [sumPerm]

theorem sumPerm_natAdd {a b : ℕ} (P : Equiv.Perm (Fin a)) (Q : Equiv.Perm (Fin b)) (i : Fin b) :
    sumPerm P Q (Fin.natAdd a i) = Fin.natAdd a (Q i) := by
  simp [sumPerm]

theorem sumPerm_sumPerm {a b : ℕ} {P : Equiv.Perm (Fin a)} {Q : Equiv.Perm (Fin b)}
    (hP : ∀ i, P (P i) = i) (hQ : ∀ i, Q (Q i) = i) (i : Fin (a + b)) :
    sumPerm P Q (sumPerm P Q i) = i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [sumPerm_castAdd, sumPerm_castAdd, hP]
  · rw [sumPerm_natAdd, sumPerm_natAdd, hQ]

theorem append_comp_sumPerm {a b : ℕ} (f : Fin a → ℕ) (g : Fin b → ℕ) (P : Equiv.Perm (Fin a))
    (Q : Equiv.Perm (Fin b)) (i : Fin (a + b)) :
    Fin.append (f ∘ P) (g ∘ Q) i = Fin.append f g (sumPerm P Q i) := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [sumPerm_castAdd, Fin.append_left, Fin.append_left]
    rfl
  · rw [sumPerm_natAdd, Fin.append_right, Fin.append_right]
    rfl

/-! ### Shrinking tapes -/

/-- **Translation of the rows of a shrinking tape**: every stage translates its rows by the
remaining lane embedded into its lane. -/
def rowsPerm (port suffix : ℕ) :
    (js : List ℕ) → (n : ℕ) → BitString (port + suffix) →
      Equiv.Perm (Fin (guessRows port suffix js n))
  | [], _, _ => Equiv.refl _
  | j :: js, n, s =>
    sumPerm
      (ShrinkVertexStep.rowShift n j (laneBits port suffix js) (3 * quarter (2 ^ j))
        (historyLaneEmbed port suffix js s))
      (rowsPerm port suffix js (n * 2 ^ tagBits (2 ^ j)) s)

theorem rowsPerm_rowsPerm (port suffix : ℕ) :
    (js : List ℕ) → (n : ℕ) → (s : BitString (port + suffix)) →
      (i : Fin (guessRows port suffix js n)) →
      rowsPerm port suffix js n s (rowsPerm port suffix js n s i) = i
  | [], _, _, _ => rfl
  | _ :: js, _, s, i =>
    sumPerm_sumPerm (ShrinkVertexStep.rowShift_rowShift _ _ _ _ _)
      (rowsPerm_rowsPerm port suffix js _ s) i

theorem rowsPerm_castAdd (port suffix j : ℕ) (js : List ℕ) (n : ℕ) (s : BitString (port + suffix))
    (i : Fin (ShrinkVertexStep.bundleCount n j (laneBits port suffix js) *
      (3 * quarter (2 ^ j)))) :
    rowsPerm port suffix (j :: js) n s (Fin.castAdd _ i) =
      Fin.castAdd _ (ShrinkVertexStep.rowShift n j (laneBits port suffix js)
        (3 * quarter (2 ^ j)) (historyLaneEmbed port suffix js s) i) :=
  sumPerm_castAdd _ _ i

theorem rowsPerm_natAdd (port suffix j : ℕ) (js : List ℕ) (n : ℕ) (s : BitString (port + suffix))
    (i : Fin (guessRows port suffix js (n * 2 ^ tagBits (2 ^ j)))) :
    rowsPerm port suffix (j :: js) n s (Fin.natAdd _ i) =
      Fin.natAdd _ (rowsPerm port suffix js (n * 2 ^ tagBits (2 ^ j)) s i) :=
  sumPerm_natAdd _ _ i

/-- **Translation of a shrinking tape**: the rows read through the translation of the rows. -/
def shrinkRowsShift (port suffix : ℕ) (js : List ℕ) (n : ℕ) (s : BitString (port + suffix))
    (w : PayloadTape (guessRows port suffix js n)) : PayloadTape (guessRows port suffix js n) :=
  w ∘ rowsPerm port suffix js n s

theorem shrinkRowsShift_castAdd (port suffix j : ℕ) (js : List ℕ) (n : ℕ)
    (s : BitString (port + suffix)) (w : PayloadTape (guessRows port suffix (j :: js) n))
    (i : Fin (ShrinkVertexStep.bundleCount n j (laneBits port suffix js) *
      (3 * quarter (2 ^ j)))) :
    shrinkRowsShift port suffix (j :: js) n s w (Fin.castAdd _ i) =
      w (Fin.castAdd _ (ShrinkVertexStep.rowShift n j (laneBits port suffix js)
        (3 * quarter (2 ^ j)) (historyLaneEmbed port suffix js s) i)) :=
  congrArg w (rowsPerm_castAdd port suffix j js n s i)

theorem shrinkRowsShift_comp_natAdd (port suffix j : ℕ) (js : List ℕ) (n : ℕ)
    (s : BitString (port + suffix)) (w : PayloadTape (guessRows port suffix (j :: js) n)) :
    shrinkRowsShift port suffix (j :: js) n s w ∘ Fin.natAdd _ =
      shrinkRowsShift port suffix js (n * 2 ^ tagBits (2 ^ j)) s (w ∘ Fin.natAdd _) :=
  funext fun i => congrArg w (rowsPerm_natAdd port suffix j js n s i)

theorem shrinkRowsShift_shrinkRowsShift (port suffix : ℕ) (js : List ℕ) (n : ℕ)
    (s : BitString (port + suffix)) (w : PayloadTape (guessRows port suffix js n)) :
    shrinkRowsShift port suffix js n s (shrinkRowsShift port suffix js n s w) = w :=
  funext fun i => congrArg w (rowsPerm_rowsPerm port suffix js n s i)

/-! ### Private tapes of blocks and iterations -/

namespace BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] (B : BlockTables K D)

/-- **Translation of the two tapes of a block** by a remaining lane `t`: the shrinking rows by
`t` placed above the port bits, and the refresh words by the translation of their regions. -/
def selectionShift {n r : ℕ} (t : BitString r) (w : B.SelectionTape n r) :
    B.SelectionTape n r :=
  (shrinkRowsShift B.port r B.degrees n (RefreshNumbering.refreshLaneEmbed B.port r t) w.1,
    fun y => w.2 (shiftNum t y))

omit [Field K] [DecidableEq D] in
theorem selectionShift_selectionShift {n r : ℕ} (t : BitString r) (w : B.SelectionTape n r) :
    B.selectionShift t (B.selectionShift t w) = w :=
  Prod.ext (shrinkRowsShift_shrinkRowsShift _ _ _ _ _ _)
    (funext fun y => congrArg w.2 (shiftNum_shiftNum_self t y))

/-- **Translation of the tapes of an iteration** by a terminal lane `s`: every block translates
its tapes by `s` embedded into its lane. -/
def tapeShift {r : ℕ} (s : BitString r) : (k n : ℕ) → B.IterationTape r k n → B.IterationTape r k n
  | 0, _, τ => τ
  | k + 1, _, τ => (B.selectionShift (B.iterationLaneEmbed r k s) τ.1, tapeShift s k _ τ.2)

omit [Field K] [DecidableEq D] in
/-- **Translating twice gives the tapes back.** -/
theorem tapeShift_involutive {r : ℕ} (s : BitString r) :
    (k n : ℕ) → (τ : B.IterationTape r k n) → B.tapeShift s k n (B.tapeShift s k n τ) = τ
  | 0, _, _ => rfl
  | k + 1, _, τ => Prod.ext (B.selectionShift_selectionShift _ τ.1)
      (tapeShift_involutive s k _ τ.2)

end BlockTables

/-! ### Words and bits -/

namespace PlacementTable.NativeBlock

open BlockTables

/-- Reindexing both axes of a matrix of words, as a permutation of the flat word tape. -/
def matrixPerm {X Y : Type} {a b : ℕ} (rows : X ≃ Fin a) (cols : Y ≃ Fin b) (f : Equiv.Perm X)
    (g : Equiv.Perm Y) : Equiv.Perm (Fin (a * b)) :=
  (((rows.prodCongr cols).trans finProdFinEquiv).symm.trans (f.prodCongr g)).trans
    ((rows.prodCongr cols).trans finProdFinEquiv)

theorem matrixWords_reindex {X Y : Type} {a b : ℕ} (rows : X ≃ Fin a) (cols : Y ≃ Fin b)
    (f : Equiv.Perm X) (g : Equiv.Perm Y) (w : X → Y → ℕ) :
    matrixWords rows cols (fun x y => w (f x) (g y)) =
      matrixWords rows cols w ∘ matrixPerm rows cols f g := by
  funext k
  simp [matrixWords, matrixPerm, Equiv.arrowCongr]

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D}
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D))

/-- **Translation of the words of a block**, as a permutation of the visit order. -/
def wordShift (r n : ℕ) (t : BitString r) : Equiv.Perm (Fin (headWords T r n)) :=
  let counted := congrArg (fun js => guessRows T.port r js n) (degrees_cons v)
  sumPerm
    (matrixPerm (finCongr counted) (Equiv.refl (Fin 8))
      (rowsPerm T.port r T.degrees n (RefreshNumbering.refreshLaneEmbed T.port r t))
      (Equiv.refl _))
    (matrixPerm (((Equiv.refl (Fin (beforeRefresh T.degrees n))).prodCongr
        (BitString.equivFin r)).trans finProdFinEquiv)
      (((Equiv.refl (Fin (2 ^ T.port))).prodCongr e).trans finProdFinEquiv)
      (lanePerm _ t) (Equiv.refl _))

/-- **The visit order of translated tapes** is the visit order read through the translation of
the words. -/
theorem visitOrder_selectionShift {r n : ℕ} (t : BitString r) (w : T.SelectionTape n r)
    (i : Fin (headWords T r n)) :
    visitOrder v e r n (T.selectionShift t w) i = visitOrder v e r n w (wordShift v e r n t i) := by
  let R := finCongr (congrArg (fun js => guessRows T.port r js n) (degrees_cons v))
  let C := Equiv.refl (Fin 8)
  let P := rowsPerm T.port r T.degrees n (RefreshNumbering.refreshLaneEmbed T.port r t)
  let Rw := ((Equiv.refl (Fin (beforeRefresh T.degrees n))).prodCongr
    (BitString.equivFin r)).trans finProdFinEquiv
  let Cw := ((Equiv.refl (Fin (2 ^ T.port))).prodCongr e).trans finProdFinEquiv
  have h₁ := matrixWords_reindex R C P (Equiv.refl _) w.1
  have h₂ := matrixWords_reindex Rw Cw (lanePerm _ t) (Equiv.refl _) w.2
  have h := append_comp_sumPerm (matrixWords R C w.1) (matrixWords Rw Cw w.2)
    (matrixPerm R C P (Equiv.refl _)) (matrixPerm Rw Cw (lanePerm _ t) (Equiv.refl _)) i
  rw [← h₁, ← h₂] at h
  exact h

/-- **Translation of the bits of a block**: every word keeps its run of bits, moved to the run of
its translate. -/
def blockBitShift (r n W : ℕ) (t : BitString r) :
    Equiv.Perm (Fin (headWords T r n * stageBits T W)) :=
  (finProdFinEquiv.symm.trans ((wordShift v e r n t).prodCongr (Equiv.refl _))).trans
    finProdFinEquiv

theorem blockBits_symm_blockBitShift {r n W : ℕ} (t : BitString r)
    (c : BitString (headWords T r n * stageBits T W)) :
    ((blockBits v e r n W).symm (c ∘ blockBitShift v e r n W t)).val =
      T.selectionShift t ((blockBits v e r n W).symm c).val := by
  apply (visitOrder v e r n).injective
  funext i
  rw [visitOrder_blockBits_symm, visitOrder_selectionShift, visitOrder_blockBits_symm]
  congr 2
  funext j
  simp [blockBitShift]

/-- **Translation of the bits of a charged guess tape** by a terminal lane `s`: every block
translates the runs of its words by `s` embedded into its lane. -/
def bitShift {r : ℕ} (s : BitString r) :
    (k n W : ℕ) → Equiv.Perm (Fin (guessBitCharge T r k n W))
  | 0, _, _ => Equiv.refl _
  | k + 1, n, W =>
    sumPerm (blockBitShift v e (T.inputLanes r k) n W (T.iterationLaneEmbed r k s))
      (bitShift s k (T.nextBases n) (T.fieldGrowth * (W + 1)))

/-- **Decoding the translated bits gives the translated tapes.** -/
theorem iterationBits_symm_bitShift {r : ℕ} (s : BitString r) :
    (k n W : ℕ) → (c : BitString (guessBitCharge T r k n W)) →
      ((iterationBits v e r k n W).symm (c ∘ bitShift v e s k n W)).val =
        T.tapeShift s k n ((iterationBits v e r k n W).symm c).val
  | 0, _, _, _ => rfl
  | k + 1, n, W, c => by
    have h₁ : (fun i => (c ∘ bitShift v e s (k + 1) n W) (Fin.castAdd _ i)) =
        (fun i => c (Fin.castAdd _ i)) ∘
          blockBitShift v e (T.inputLanes r k) n W (T.iterationLaneEmbed r k s) :=
      funext fun i => congrArg c (sumPerm_castAdd _ _ i)
    have h₂ : (fun i => (c ∘ bitShift v e s (k + 1) n W) (Fin.natAdd _ i)) =
        (fun i => c (Fin.natAdd _ i)) ∘
          bitShift v e s k (T.nextBases n) (T.fieldGrowth * (W + 1)) :=
      funext fun i => congrArg c (sumPerm_natAdd _ _ i)
    refine Prod.ext ?_ ?_
    · exact (congrArg (fun c' => ((blockBits v e (T.inputLanes r k) n W).symm c').val) h₁).trans
        (blockBits_symm_blockBitShift v e _ _)
    · exact (congrArg (fun c' => ((iterationBits v e r k (T.nextBases n)
        (T.fieldGrowth * (W + 1))).symm c').val) h₂).trans (iterationBits_symm_bitShift s k _ _ _)

end PlacementTable.NativeBlock

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
