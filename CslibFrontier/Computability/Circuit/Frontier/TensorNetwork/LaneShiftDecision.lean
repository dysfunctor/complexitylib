/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftWidths

/-!
# Accepted tapes are closed under translation

Two decision certificates on one level, whose input widths agree under translation, accept
translated tapes together: when the first certificate accepts a tape, the second accepts its
translate, with a summand of the same layout bits whose output widths agree under translation.

The certificates are compared by induction on the first, with the level of the second only
equal to that of the first. Every index set is the set of legal rows for the old widths, and the
old widths at a translated row are those at the row, so legality is transported row by row.

## Main results

* `ShrinkDecisionTree.read_shrinkRowsShift`: a shrinking decision tree.
* `BlockTables.BlockDecision.read_selectionShift`: a block.
* `BlockTables.IterationDecision.read_tapeShift`: an iteration.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

/-- A prefix followed by a suffix is accepted precisely when both parts are. -/
theorem PayloadCodec.append_read_some {m n : ℕ} {I : Type} {J : I → Type} (a : PayloadCodec m I)
    (b : ∀ i, PayloadCodec n (J i)) (t : PayloadTape (m + n)) (x : Sigma J) :
    (a.append b).read t = some x ↔
      a.read (t ∘ Fin.castAdd n) = some x.1 ∧ (b x.1).read (t ∘ Fin.natAdd m) = some x.2 := by
  change (a.read (t ∘ Fin.castAdd n)).bind
      (fun i => ((b i).read (t ∘ Fin.natAdd m)).map (Sigma.mk i)) = some x ↔ _
  constructor
  · intro h
    cases ha : a.read (t ∘ Fin.castAdd n) with
    | none => simp [ha] at h
    | some i =>
      cases hb : (b i).read (t ∘ Fin.natAdd m) with
      | none => simp [ha, hb] at h
      | some k =>
        simp only [ha, hb, Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        exact ⟨rfl, hb⟩
  · rintro ⟨h₁, h₂⟩
    rw [h₁, Option.bind_some, h₂, Option.map_some]

namespace BinaryLane

open Geometry SixPartyLayout ShrinkVertexStep

namespace ShrinkDecisionTree

variable {K : Type} [Field K] {S : ShrinkGrid K} {port suffix : ℕ}

/-- **A shrinking decision tree accepts translated tapes.** Two trees on one level, with input
widths agreeing under translation: when the first accepts a tape, the second accepts its
translate, with a history of the same layout bits and output widths agreeing under translation. -/
theorem read_shrinkRowsShift (s : BitString (port + suffix)) {js : List ℕ} {n : ℕ}
    {A₁ : Level n (2 ^ js.headD port) (laneBits port suffix js)} {N₁ : A₁.Network K} {I₁ : Type}
    {F₁ : I₁ → Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
    {H₁ : (i : I₁) → (F₁ i).Network K}
    {P₁ : (i : I₁) → ShrinkVertexHistory port suffix js A₁ (F₁ i)}
    {c₁ : PayloadCodec (guessRows port suffix js n) I₁}
    (d₁ : ShrinkDecisionTree S port suffix js A₁ N₁ I₁ F₁ H₁ P₁ c₁) :
    ∀ {A₂ : Level n (2 ^ js.headD port) (laneBits port suffix js)} {N₂ : A₂.Network K}
      {I₂ : Type} {F₂ : I₂ → Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      {H₂ : (i : I₂) → (F₂ i).Network K}
      {P₂ : (i : I₂) → ShrinkVertexHistory port suffix js A₂ (F₂ i)}
      {c₂ : PayloadCodec (guessRows port suffix js n) I₂},
      A₁ = A₂ → ShrinkDecisionTree S port suffix js A₂ N₂ I₂ F₂ H₂ P₂ c₂ →
      (∀ a, N₂.width (shiftNum (historyLaneEmbed port suffix js s) a) = N₁.width a) →
      ∀ {w : PayloadTape (guessRows port suffix js n)} {i : I₁}, c₁.read w = some i →
      ∃ i', c₂.read (shrinkRowsShift port suffix js n s w) = some i' ∧
        (P₂ i').layouts = (P₁ i).layouts ∧ ∀ a, (H₂ i').width (shiftNum s a) = (H₁ i).width a := by
  induction d₁ with
  | nil A N =>
    intro A₂ N₂ I₂ F₂ H₂ P₂ c₂ hA d₂ hw w i _
    subst hA
    cases d₂
    exact ⟨(), rfl, rfl, hw⟩
  | @cons j n js A N I B M place idx B₀ source demands terms widths J F H paths codecs branches
      ih =>
    intro A₂ N₂ I₂ F₂ H₂ P₂ c₂ hA d₂ hw w x h
    subst hA
    cases d₂ with
    | @cons _ _ _ _ _ _ B' M' place' idx' _ source' demands' terms' _ _ _ _ _ codecs' branches' =>
    let t := historyLaneEmbed port suffix js s
    let R := rowShift n j (laneBits port suffix js) (3 * quarter (2 ^ j)) t
    obtain ⟨h₁, h₂⟩ := (PayloadCodec.append_read_some _ _ _ _).mp h
    have hrow : ∀ row, (idx.rows x.1 row).val = w (Fin.castAdd _ row) :=
      (PayloadCodec.ofIndex_read_eq_some _ _ _).mp h₁
    have hw' := width_shiftNum_symm hw
    have hdem (row) : idx'.demand row = idx.demand (R row) := by
      rw [demands', demands, source.demandAt_rowShift t hw' row]
      exact source.demandAt_motifAt_congr source' N₂ row
    have hdir (row) : idx'.direction row = idx.direction (R row) :=
      funext fun e => Fin.ext ((idx'.direction_eq row e).trans
        ((congrArg (fun old => gridDirection old S.resolution S.power e) (hdem row)).trans
          (idx.direction_eq _ e).symm))
    have legal (row) : LegalPayload S.rate.num.toNat (-S.rate.num).toNat S.rate.den S.allowance
        (gridCopies (idx'.demand row) S.resolution S.power) S.power
        (S.shape (idx'.direction row)).bound (idx'.demand row) (w (Fin.castAdd _ (R row))) := by
      rw [hdir row, hdem row, ← hrow]
      exact (idx.rows x.1 (R row)).property
    let i' := idx'.rows.symm fun row => ⟨w (Fin.castAdd _ (R row)), legal row⟩
    have hi' (row) : (idx'.rows i' row).val = w (Fin.castAdd _ (R row)) := by
      simp only [i', Equiv.apply_symm_apply]
    have read₁ : (PayloadCodec.ofIndex idx').read
        (shrinkRowsShift port suffix (j :: js) n s w ∘ Fin.castAdd _) = some i' :=
      (PayloadCodec.ofIndex_read_eq_some _ _ _).mpr fun row =>
        (hi' row).trans (shrinkRowsShift_castAdd port suffix j js n s w row).symm
    obtain ⟨term, hM, _, hlay, grid, hrows⟩ := terms x.1
    obtain ⟨term', hM', _, hlay', grid', hrows'⟩ := terms' i'
    have hwidth (row) : term'.width ((place' i').motifAt row) =
        term.width ((place x.1).motifAt (R row)) := by
      refine grid.width_eq_across S grid' ((hrows' row).1.trans ((hdem row).trans
        (hrows (R row)).1.symm)) fun p => ((hrows' row).2.2 p).trans ?_
      rw [hi', ← hrow]
      exact ((hrows (R row)).2.2 p).symm
    have hlayout := layout_eq_of_rows (place x.1) (place' i') hlay hlay' R hwidth
    obtain ⟨hB, hout⟩ := outputWidth_shift_of_rows (place x.1) (place' i') hlayout.symm t term
      term' hwidth
    have hBM (a) : (M' i').width (shiftNum t a) = (M x.1).width a := by
      rw [hM, hM']
      exact hout a
    obtain ⟨v', hv', hlays, hH⟩ := ih x.1 hB (branches' i') hBM h₂
    refine ⟨⟨i', v'⟩, (PayloadCodec.append_read_some _ _ _ _).mpr ⟨read₁, ?_⟩,
      congrArg₂ List.cons hlayout hlays, hH⟩
    exact (congrArg (codecs' i').read (shrinkRowsShift_comp_natAdd port suffix j js n s w)).trans
      hv'

end ShrinkDecisionTree

namespace BlockTables

open PortRefresh RotationMap RefreshNumbering

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {B : BlockTables K D}

/-- **A refresh decoder accepts translated words**, with expander widths agreeing under
translation. -/
theorem refresh_read_shift (v : B.Valid) {n r : ℕ} (t : BitString r)
    {L L' : Level n (2 ^ B.port) (B.port + r)} (hL : L = L') {N : L.Network K}
    {N' : L'.Network K}
    (hw : ∀ a, N'.width (shiftNum (refreshLaneEmbed B.port r t) a) = N.width a) {J J' : Type}
    (raw : (plan L N).RawIndex B.table B.degree B.portRate B.portCharge J)
    (raw' : (plan L' N').RawIndex B.table B.degree B.portRate B.portCharge J')
    {out : J → (L.refresh B.graph v.portOrder v.loopless B.slots).Network K}
    {out' : J' → (L'.refresh B.graph v.portOrder v.loopless B.slots).Network K}
    (selected : J → (plan L N).PortTerm (G := B.graph) (K := K))
    (selected' : J' → (plan L' N').PortTerm (G := B.graph) (K := K))
    (agrees : ∀ k, out k = termNetwork L N v.portOrder v.loopless B.slots (selected k))
    (agrees' : ∀ k, out' k = termNetwork L' N' v.portOrder v.loopless B.slots (selected' k))
    (indexed : ∀ k, (selected k).IndexedPayload B.degree B.resolution B.power
      B.portRate B.portCharge)
    (indexed' : ∀ k, (selected' k).IndexedPayload B.degree B.resolution B.power
      B.portRate B.portCharge)
    (readback : ∀ k x e, (((indexed k).indices x).val e).val = ((raw.rows k) x).val e)
    (readback' : ∀ k x e, (((indexed' k).indices x).val e).val = ((raw'.rows k) x).val e)
    {w : Fin n × BitString r → Fin (2 ^ B.port) × D → ℕ} {k : J}
    (h : (SelectionDecoder.refresh raw).read w = some k) :
    ∃ k', (SelectionDecoder.refresh raw').read (fun y => w (shiftNum t y)) = some k' ∧
      ∀ a, (out' k').width (shiftNum t a) = (out k).width a := by
  subst hL
  have hblock (y : Fin n × BitString r) :
      (plan L N').blockWidth y = (plan L N).blockWidth (shiftNum t y) := by
    rw [← blockWidth_shift L t hw (shiftNum t y), shiftNum_shiftNum_self]
  obtain ⟨k', hk', hrows⟩ := SelectionDecoder.refresh_read_comp raw raw' (shiftNum t) hblock h
  refine ⟨k', hk', fun a => ?_⟩
  rw [agrees' k', agrees k]
  refine termNetwork_width_shift L t v.portOrder v.loopless B.slots hw (selected k)
    (selected' k') (fun y => funext fun e => ?_) a
  rw [BundlePlan.PortTerm.width_eq_indexed (indexed' k'),
    BundlePlan.PortTerm.width_eq_indexed (indexed k), readback', readback, hrows,
    shiftNum_shiftNum_self, blockWidth_shift L t hw y]

/-- **A block decision accepts translated tapes.** Two block decisions on one level, with input
widths agreeing under translation by the block lane of `t`: when the first accepts a tape, the
second accepts its translate, with a block of the same layout bits whose output widths agree
under translation by `t`. -/
theorem BlockDecision.read_selectionShift {v : B.Valid} {n r : ℕ} (t : BitString r)
    {L₁ L₂ : Level n B.degree (laneBits B.port r B.degrees)} (hL : L₁ = L₂)
    {N₁ : L₁.Network K} {N₂ : L₂.Network K} {I₁ I₂ : Type}
    {F₁ : I₁ → Level (B.nextBases n) B.degree r} {F₂ : I₂ → Level (B.nextBases n) B.degree r}
    {M₁ : (i : I₁) → (F₁ i).Network K} {M₂ : (i : I₂) → (F₂ i).Network K}
    {P₁ : (i : I₁) → BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L₁ (F₁ i)}
    {P₂ : (i : I₂) → BlockVertexHistory B.graph v.portOrder v.loopless B.slots B.degrees L₂ (F₂ i)}
    {dec₁ : SelectionDecoder (B.SelectionTape n r) I₁}
    {dec₂ : SelectionDecoder (B.SelectionTape n r) I₂}
    (d₁ : B.BlockDecision v N₁ I₁ F₁ M₁ P₁ dec₁) (d₂ : B.BlockDecision v N₂ I₂ F₂ M₂ P₂ dec₂)
    (hw : ∀ a, N₂.width (shiftNum (BlockVertexHistory.blockLaneEmbed B.port r B.degrees t) a) =
      N₁.width a)
    {w : B.SelectionTape n r} {i : I₁} (h : dec₁.read w = some i) :
    ∃ i', dec₂.read (B.selectionShift t w) = some i' ∧ (P₂ i').layouts = (P₁ i).layouts ∧
      ∀ a, (M₂ i').width (shiftNum t a) = (M₁ i).width a := by
  subst hL
  cases d₁ with
  | pair decision _ _ raw selected agrees indexed readback _ =>
  cases d₂ with
  | pair decision' _ _ raw' selected' agrees' indexed' readback' _ =>
  obtain ⟨w₁, w₂⟩ := w
  obtain ⟨h₁, h₂⟩ := (SelectionDecoder.pair_read_some _ _ _ _ _).mp h
  obtain ⟨k, hk, hlay, hM⟩ :=
    decision.read_shrinkRowsShift (refreshLaneEmbed B.port r t) rfl decision' hw h₁
  obtain ⟨hF, -⟩ := ShrinkVertexHistory.eq_of_layouts _ _ hlay.symm
  obtain ⟨k', hk', hout⟩ := refresh_read_shift v t hF hM (raw i.1) (raw' k) (selected i.1)
    (selected' k) (agrees i.1) (agrees' k) (indexed i.1) (indexed' k) (readback i.1)
    (readback' k) h₂
  exact ⟨⟨k, k'⟩, (SelectionDecoder.pair_read_some _ _ _ _ _).mpr ⟨hk, hk'⟩, hlay, hout⟩

/-- **An iteration decision accepts translated tapes.** Two iteration decisions on one level,
with input widths agreeing under translation by the lane of `s`: when the first accepts a tape,
the second accepts its translate, with a placement history of the same layout bits whose output
widths agree under translation by `s`. -/
theorem IterationDecision.read_tapeShift {v : B.Valid} {r : ℕ} (s : BitString r) {t n : ℕ}
    {L₁ : Level n B.degree (B.inputLanes r t)} {N₁ : L₁.Network K} {I₁ : Type}
    {F₁ : I₁ → Level (B.outputBases t n) B.degree r} {M₁ : (i : I₁) → (F₁ i).Network K}
    {P₁ : (i : I₁) → VertexIteration B r t L₁ (F₁ i)}
    {dec₁ : SelectionDecoder (B.IterationTape r t n) I₁}
    (d₁ : B.IterationDecision v r t L₁ N₁ I₁ F₁ M₁ P₁ dec₁) :
    ∀ {L₂ : Level n B.degree (B.inputLanes r t)} {N₂ : L₂.Network K} {I₂ : Type}
      {F₂ : I₂ → Level (B.outputBases t n) B.degree r} {M₂ : (i : I₂) → (F₂ i).Network K}
      {P₂ : (i : I₂) → VertexIteration B r t L₂ (F₂ i)}
      {dec₂ : SelectionDecoder (B.IterationTape r t n) I₂},
      L₁ = L₂ → B.IterationDecision v r t L₂ N₂ I₂ F₂ M₂ P₂ dec₂ →
      (∀ a, N₂.width (shiftNum (B.iterationLaneEmbed r t s) a) = N₁.width a) →
      ∀ {τ : B.IterationTape r t n} {i : I₁}, dec₁.read τ = some i →
      ∃ i', dec₂.read (B.tapeShift s t n τ) = some i' ∧ (P₂ i').layouts = (P₁ i).layouts ∧
        ∀ a, (M₂ i').width (shiftNum s a) = (M₁ i).width a := by
  induction d₁ with
  | nil L N =>
    intro L₂ N₂ I₂ F₂ M₂ P₂ dec₂ hL d₂ hw τ i _
    subst hL
    cases d₂
    exact ⟨(), rfl, rfl, hw⟩
  | cons decision _ ih =>
    intro L₂ N₂ I₂ F₂ M₂ P₂ dec₂ hL d₂ hw τ x h
    subst hL
    cases d₂ with
    | cons decision' subtrees' =>
    obtain ⟨τ₁, τ₂⟩ := τ
    obtain ⟨h₁, h₂⟩ := (SelectionDecoder.pair_read_some _ _ _ _ _).mp h
    obtain ⟨i', hi', hlay, hH⟩ :=
      BlockDecision.read_selectionShift (B.iterationLaneEmbed r _ s) rfl decision decision' hw h₁
    obtain ⟨hA, -⟩ := BlockVertexHistory.eq_of_layouts _ _ hlay.symm
    obtain ⟨j', hj', hlays, hM⟩ := ih x.1 hA (subtrees' i') hH h₂
    exact ⟨⟨i', j'⟩, (SelectionDecoder.pair_read_some _ _ _ _ _).mpr ⟨hi', hj'⟩,
      congrArg₂ List.cons hlay hlays, hM⟩

end BlockTables

end BinaryLane

end Cslib.Circuits.Frontier.ShrinkPacking
