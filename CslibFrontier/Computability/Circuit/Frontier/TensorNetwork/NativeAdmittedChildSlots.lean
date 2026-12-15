/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedSlots
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildDartTable

/-!
# Constructing slot records from the graph and an admitted shrinking payload

The program starts with the old graph, old widths, public grid shapes and guessed
words. For each represented child of the weighted expansion it verifies the payload,
chooses the layout and materializes every cut and width, preserving the motif identifiers.
The resulting rows lie below the child ranking workspace, so later numbering and
routing passes preserve all five parts of the admission record.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeSelectedSlots

open WordRAM Geometry SixPartyLayout ShrinkVertexStep

/-- Registers of graph admission, layout selection and physical slot construction. -/
abbrev Registers (k : ℕ) := NativeOrdered.Registers k + 23 + 53 + 10 + 3 + 78

/-- The actual selected row words identify a legal child of the full physical guess family. -/
theorem exists_selected_index {K : Type} [Field K] (S : ShrinkGrid K) {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K) {pad}
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out pad)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (words : Fin (bundleCount n j r * (3 * quarter (2 ^ j))) → Fin 8 → ℕ)
    (tape : ∀ i e, ((grid.choice (step.motifAt i)).val e).val =
      words i (NativeAdmission.supplyOrder.symm e)) :
    let m := bundleCount n j r * (3 * quarter (2 ^ j))
    ∃ (I : Type) (idx : S.GuessIndex m I) (child : I),
      (∀ i, (idx.rows child i).val = words i) ∧
      ∀ i, let a := step.motifAt i
        term.order.demandAt (step.inputNetwork N).width a = idx.demand i ∧
        grid.direction a = idx.direction i ∧ ∀ e, ((grid.choice a).val e).val =
          (idx.rows child i).val (NativeAdmission.supplyOrder.symm e) := by
  intro m
  let P := step.inputNetwork N
  let decode := S.decodeGuesses term.order P.width grid.direction step.motifAt
  let child := decode.symm grid.choice
  let idx : S.GuessIndex m (S.WordAssignments term.order P.width grid.direction step.motifAt) :=
    ⟨fun i => term.order.demandAt P.width (step.motifAt i),
      fun i => grid.direction (step.motifAt i), fun i => grid.direction_eq (step.motifAt i),
      Equiv.refl _⟩
  have read (i : Fin m) (e : Supply) : ((grid.choice (step.motifAt i)).val e).val =
      (idx.rows child i).val (NativeAdmission.supplyOrder.symm e) := by
    change _ = (child i).val (NativeAdmission.supplyOrder.symm e)
    exact S.encodeGuesses_read term.order P.width grid.direction step.motifAt grid.choice i e
  have matchRows (i : Fin m) : (idx.rows child i).val =
      words i := by
    funext c
    simpa only [Equiv.symm_apply_apply] using
      (read i (NativeAdmission.supplyOrder c)).symm.trans (tape i (NativeAdmission.supplyOrder c))
  exact ⟨_, idx, child, matchRows, fun i => ⟨rfl, rfl, read i⟩⟩

/-- One program per public degree pair constructs all physical records of any admitted child.
The initial registers and the three successive scratch regions depend only on public data. -/
theorem exists_builder : ∃ (k C : ℕ)
    (program : ℕ → ℕ → Code .exact (Registers k)),
    ∀ {K I : Type} [Field K] (S : ShrinkGrid K) {n j r out w base wb R guesses shapes : ℕ}
      {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
      (T : Tables) (step : ShrinkVertexStep A B) (N : A.Network K) (mem : ℕ → ℕ),
      let src := arcCount n j r
      let bundles := bundleCount n j r
      let q := Geometry.quarter (2 ^ j)
      let m := bundles * (3 * q)
      let desc := base + 2 * src + bundles + 2 * src + src + src
      let L : NativePayloadLevel.Tables := ⟨desc, guesses, shapes, desc + m * 4⟩
      let table := L.widths + m * 8
      let dst := table + 16
      let arcs := (n * 2 ^ tagBits (2 ^ j)) * out * 2 ^ r
      ∀ (idx : S.GuessIndex m I) (child : I)
        (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
          (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
        (grid : S.SelectedGridTerm (step.inputNetwork N) term),
      term.order = relativeBundleOrder step.geometry → step.layout = cheaperLayout term.width →
      (∀ i, (idx.rows child i).val = fun c => mem (guesses + i.val * 8 + c.val)) →
      (∀ i, let a := step.motifAt i
        term.order.demandAt (step.inputNetwork N).width a = idx.demand i ∧
        grid.direction a = idx.direction i ∧ ∀ e, ((grid.choice a).val e).val =
          (idx.rows child i).val (NativeAdmission.supplyOrder.symm e)) →
      (∀ z, Fits w (mem z)) → T.Allocated n (2 ^ j) base → T.Holds step mem →
      wb + src ≤ base → (∀ e : Fin src, mem (wb + e.val) = N.width ((arcNumber n _ _).symm e)) →
      (∀ e, N.width e ≤ R) → Fits w (q * R) → Fits w (2 ^ shrinkBits j r) →
      Fits w (4 * (3 * q)) → Fits w 80 → guesses + m * 8 ≤ base →
      shapes + (S.resolution + 1) * (S.resolution + 1) ≤ base →
      NativeGridAdmission.Holds S.resolution (fun z => (S.shape z).bound) shapes mem →
      0 < S.resolution → 0 < S.power → Fits w (S.power * S.resolution) →
      Fits w (dst + arcs * 6) → Fits w out →
      (let W := (R + 1) * S.fieldFactor
       let D := 4 * R ^ 2
       Fits w W ∧ Fits w D ∧
         Fits w (31 * S.rate.den * (82 * W ^ 2) + 80 * (-S.rate.num).toNat * D) ∧
         Fits w (80 * S.rate.num.toNat * D + 80 * S.rate.den * S.allowance) ∧
         Fits w (m * (41 * W ^ 2))) →
      let prep := NativeOrdered.banks (NativePieceTable.initial k T n j r base wb mem)
        (NativeGraphAdmission.regs S m L)
      let args : Fin 10 → ℕ := ![L.widths, m, 0, 0, 0, 0, 0, 0, 0, 0]
      ∃ z, ExecWithin w (program j out) (initial (NativeOrdered.banks
          (R := NativeOrdered.Registers k + 23 + 53) (S := 10) prep args)
          n j r out L.widths table dst) z
          (C * (src + bundles + 1) + (59 * src + 2) + ((13 * bundleStride j + 24) * src + 5) +
            (bundles * (8 * q + 25 * (3 * q) + 17) + 8) + (225 * m + 7) +
            51 * m + 106 * arcs + 65) ∧
        (∀ a (c : Fin 6), z.mem (dst + (step.slotRow.symm a).val * 6 + c.val) =
          NativeSlotRecord.fields step term.width a c) ∧
        (∀ i : Fin m, z.mem (desc + i.val * 4 + 2) =
          (arcNumber n _ _ (step.motifArc (step.motifAt i))).val) ∧
        (∀ (i : Fin m) (col : Fin 8), z.mem (L.widths + i.val * 8 + col.val) =
          term.width (step.motifAt i) (NativeAdmission.supplyOrder col)) ∧
        NativeGraphAdmission.DemandImage
          (fun i => term.order.demandAt (step.inputNetwork N).width (step.motifAt i)) desc z.mem ∧
        NativePieceTable.PieceImage step N desc z.mem ∧
        (∀ a < base, z.mem a = mem a) ∧
        z.regs (Fin.castAdd 78 (Fin.castAdd 3
          (Fin.natAdd (NativeOrdered.Registers k + 23 + 53) NativeLayout.result))) =
          step.layout.toNat ∧
        z.regs (Fin.castAdd 78 (Fin.castAdd 3 (Fin.castAdd 10
          (Fin.natAdd (NativeOrdered.Registers k + 23) NativePayloadLevel.result)))) = 1 := by
  obtain ⟨k, C, p, runAdmission⟩ := NativeGraphAdmission.exists_builder
  let pre := NativeOrdered.followedBy (R := NativeOrdered.Registers k + 23 + 53)
    (S := 10) p NativeLayout.code
  refine ⟨k, C, fun j out => code pre
    (Fin.natAdd (NativeOrdered.Registers k + 23 + 53) NativeLayout.result) (2 ^ j) out, ?_⟩
  intro K I inst S n j r out w base wb R guesses shapes A B T step N mem src bundles q m
    desc L table dst arcs idx child term grid order selected matchRows physical fit alloc graph
    wEnd widths bounded mass lanes stride big gEnd sEnd shape resPos powPos span room degree
    budget prep args
  obtain ⟨W, D, lower, upper, scores⟩ := budget
  have demands (i : Fin m) := (physical i).1.symm
  simp only [order] at demands
  have cap : Fits w table := room.of_le (by dsimp [dst]; omega)
  obtain ⟨y, run, verdict, raw, ids, demandImage, pieceImage, old⟩ :=
    runAdmission S T step N mem idx demands fit alloc graph wEnd widths bounded mass lanes
      stride big gEnd sEnd shape resPos powPos span cap ⟨W, D, lower, upper⟩
  have size := step.slotRow_count
  change _ = arcs at size
  obtain ⟨z, done, records, frame, flag, regs⟩ := accepted_exec step N term grid selected bounded
    idx child _ matchRows physical run raw (le_refl table) (le_refl dst) (size.symm ▸ room)
    degree (big.of_le (by decide : 20 ≤ 80)) scores W
  have earlier (a : ℕ) (h : a < table) : z.mem a = y.mem a :=
    frame a (.inl h) (.inl (by dsimp [dst]; omega))
  have descEnd : desc + m * 4 ≤ table := by
    change desc + m * 4 ≤ desc + m * 4 + m * 8
    omega
  have first : base ≤ desc := by dsimp [desc]; omega
  have supplies (i : Fin m) (col : Fin 8) : z.mem (L.widths + i.val * 8 + col.val) =
      term.width (step.motifAt i) (NativeAdmission.supplyOrder col) := by
    rw [earlier _ (by change L.widths + _ + _ < L.widths + m * 8; have := i.isLt
                      have := col.isLt; omega), raw]
    obtain ⟨demand, _, payload⟩ := physical i
    exact NativeGraphAdmission.accepted_width step N term grid idx child i _ col _ (matchRows i)
      demand payload
  have demandEq : idx.demand =
      fun i => term.order.demandAt (step.inputNetwork N).width (step.motifAt i) :=
    funext fun i => (physical i).1.symm
  have retained := demandImage.congr_prefix (fun k h => earlier k (h.trans_le descEnd))
  have keptPieces := pieceImage.congr_prefix (fun k h => earlier k (h.trans_le descEnd))
  exact ⟨z, by simpa only [size] using done, records,
    fun i => (earlier _ (by have := i.isLt; omega)).trans (ids i), supplies, demandEq ▸ retained,
    keptPieces,
    fun a ha => (earlier _ (by omega)).trans (old a ha),
    flag,
    (regs _).trans (verdict.mpr ⟨child, matchRows⟩)⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeSelectedSlots

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep

/-- Public addresses and dimensions of one shrinking run. -/
structure Arena where
  motifs : ℕ
  desc : ℕ
  slots : ℕ
  count : ℕ
  rankBase : ℕ
  widths : ℕ
  routes : ℕ

/-- Lay out admission, cuts, ranking, and the consecutive output tapes. -/
@[expose] def arena (n j r out base : ℕ) : Arena :=
  let src := arcCount n j r
  let bundles := bundleCount n j r
  let motifs := bundles * (3 * quarter (2 ^ j))
  let desc := base + 2 * src + bundles + 2 * src + src + src
  let slots := desc + motifs * 4 + motifs * 8 + 16
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let v := nodes * 2 ^ r
  let count := nodes * out * 2 ^ r
  let rankBase := slots + count * 6
  let first := NativeChildDartTable.dartBase rankBase v count
  let second := NativeChildDartTable.dartBase (first + count) v count
  let widths := second + count
  ⟨motifs, desc, slots, count, rankBase, widths, widths + count⟩

/-- All admission and slot records precede the child ranking workspace. -/
theorem descriptors_before_rankBase (n j r out base : ℕ) :
    let a := arena n j r out base
    a.desc + a.motifs * 4 ≤ a.rankBase := by
  dsimp only [arena]
  omega

/-- Ranking takes place above the previously allocated graph. -/
theorem base_before_rankBase (n j r out base : ℕ) :
    base ≤ (arena n j r out base).rankBase := by
  dsimp only [arena]
  omega

/-- Both dart tables lie between the start of ranking and the output routes. -/
theorem rankBase_before_routes (n j r out base : ℕ) :
    (arena n j r out base).rankBase ≤ (arena n j r out base).routes := by
  dsimp only [arena, NativeChildDartTable.dartBase, NativeChildRankProducer.rankBase]
  omega

/-- Shrinking records retained for later reconstruction of the local contraction. -/
structure Rows {K : Type} {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)
    (a : Arena) (width : step.geometry.Motif → Supply → ℕ)
    (network : A.Network K) (mem : ℕ → ℕ) : Prop where
  cuts : ∀ slot (col : Fin 6), mem (a.slots + (step.slotRow.symm slot).val * 6 + col.val) =
    NativeSlotRecord.fields step width slot col
  motif : ∀ i, mem (a.desc + i.val * 4 + 2) =
    (arcNumber n _ _ (step.motifArc (step.motifAt i))).val
  supply : ∀ i (col : Fin 8), mem (a.desc + a.motifs * 4 + i.val * 8 + col.val) =
    width (step.motifAt i) (NativeAdmission.supplyOrder col)
  demand : NativeGraphAdmission.DemandImage
    (fun i : Fin (bundleCount n j r * (3 * quarter (2 ^ j))) =>
      (relativeBundleOrder step.geometry).demandAt (step.inputNetwork network).width
        (step.motifAt i))
    a.desc mem
  pieces : NativePieceTable.PieceImage step network a.desc mem

variable {K : Type} {n j r out base : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} {step : ShrinkVertexStep A B}
    {width : step.geometry.Motif → Supply → ℕ} {network : A.Network K}
    {old newMem : ℕ → ℕ}

/-- Read a cut by its physical index in the slot table. -/
theorem Rows.slot {a : Arena} (rows : Rows step a width network old) :
    ∀ i (col : Fin 6), old (a.slots + Fin.val i * 6 + col.val) =
      NativeSlotRecord.fields step width (step.slotRow i) col := by
  intro i col
  simpa only [Equiv.symm_apply_apply] using rows.cuts (step.slotRow i) col

/-- Writes starting at the ranking workspace leave the admitted rows intact. -/
theorem Rows.of_frame (rows : Rows step (arena n j r out base) width network old)
    (frame : ∀ addr < (arena n j r out base).rankBase, newMem addr = old addr) :
    Rows step (arena n j r out base) width network newMem := by
  set a := arena n j r out base
  have size := step.slotRow_count
  change _ = a.count at size
  have slots : a.slots + a.count * 6 = a.rankBase := rfl
  have supplyEnd : a.desc + a.motifs * 4 + a.motifs * 8 ≤ a.slots := Nat.le_add_right ..
  have descriptor (addr : ℕ) (h : addr < a.desc + a.motifs * 4) : newMem addr = old addr :=
    frame addr (by omega)
  refine ⟨fun s col => ?_, fun k => ?_, fun k col => ?_,
    rows.demand.congr_prefix descriptor, rows.pieces.congr_prefix descriptor⟩
  · have h := (step.slotRow.symm s).isLt.trans_le size.le
    have hc := col.isLt
    exact (frame _ (by omega)).trans (rows.cuts s col)
  · have h : k.val < a.motifs := k.isLt
    exact (frame _ (by omega)).trans (rows.motif k)
  · have h : k.val < a.motifs := k.isLt
    have hc := col.isLt
    exact (frame _ (by omega)).trans (rows.supply k col)

/-- The same rows survive any computation that preserves the completed output tapes. -/
theorem Rows.of_tape_frame (rows : Rows step (arena n j r out base) width network old)
    (frame : let a := arena n j r out base
             ∀ addr < a.routes + a.count, newMem addr = old addr) :
    Rows step (arena n j r out base) width network newMem :=
  rows.of_frame fun k hk =>
    frame k (hk.trans_le ((rankBase_before_routes ..).trans (Nat.le_add_right ..)))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
