/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalCompactCatalog
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkFieldBounds
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkOldWireKernel

/-!
# Compiling halo quantities and terminal departure widths into `CompactReg`

This module replaces the width-indexed lookup tables of `BlockTables.regProg` with a `W`-free
`List Recipe.CompactReg` program (`compileQuantities`) that evaluates every halo quantity in
`history.quantities v e ∅ {x}` — plus the `T.degree` terminal departure widths at `x` — using
only binary arithmetic registers (`word`, `const`, `sum`, `balanced`, `gridCopies`, `linear`).

## Main definitions

* `ShrinkVertexStep.emitMotifDemand`, `ShrinkVertexStep.emitArcWidth`: compact register emitters
  for a shrinking motif's demand/copies and output arc width.
* `RefreshNumbering.planTieArc`: a compact register emitter for a refresh region's tie widths,
  copy count, and restored arc width.
* `BlockTables.VertexIteration.compileQuantities`: compiles `history.quantities v e ∅ {x}` in
  rank-sorted order into a `List CompactReg` and a register map `HaloQuantity → ℕ`.

## Main results

* `SelectedBlocks.widthAt_le`, `tapeWord_lt_of_tapeFits`: uniform bounds on all intermediate
  stage widths and tape words across a depth-`k` iteration.
* `VertexIteration.runCompactRegs_compileQuantities`: every listed halo quantity evaluates to
  `sel.value e q` when the register cap `bound` exceeds `qtyCeiling T k W Wd`.
* `VertexIteration.length_compileQuantities_le`: a `W`-free bound on the register count.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open Recipe Geometry SixPartyLayout PortRefresh RotationMap
open NativeOwnerSchedule PlacementTable.NativeBlock BlockTables

/-! ### Uniform bounds on stage widths and tape words -/

/-- Uniform upper bound on `max (quarter (2 ^ j) + 2 ^ j)` over a degree list and port exponent. -/
def maxStageDeg (port : ℕ) (js : List ℕ) : ℕ :=
  js.foldl (fun acc j => max acc (quarter (2 ^ j) + 2 ^ j)) (quarter (2 ^ port) + 2 ^ port)

theorem pow_port_le_maxStageDeg (port : ℕ) (js : List ℕ) :
    2 ^ port ≤ maxStageDeg port js := by
  have go : ∀ (acc : ℕ) (l : List ℕ),
      acc ≤ l.foldl (fun a j => max a (quarter (2 ^ j) + 2 ^ j)) acc := by
    intro acc l
    induction l generalizing acc with
    | nil => exact le_rfl
    | cons j l ih => exact (le_max_left acc _).trans (ih _)
  exact (Nat.le_add_left _ _).trans (go _ js)

theorem quarter_head_le_maxStageDeg (port j : ℕ) (js : List ℕ) :
    quarter (2 ^ j) ≤ maxStageDeg port (j :: js) := by
  have go : ∀ (acc : ℕ) (l : List ℕ),
      acc ≤ l.foldl (fun a k => max a (quarter (2 ^ k) + 2 ^ k)) acc := by
    intro acc l
    induction l generalizing acc with
    | nil => exact le_rfl
    | cons k l ih => exact (le_max_left acc _).trans (ih _)
  exact (Nat.le_add_right _ _).trans ((le_max_right _ _).trans (go _ js))

theorem pow_head_le_maxStageDeg (port j : ℕ) (js : List ℕ) :
    2 ^ j ≤ maxStageDeg port (j :: js) := by
  have go : ∀ (acc : ℕ) (l : List ℕ),
      acc ≤ l.foldl (fun a k => max a (quarter (2 ^ k) + 2 ^ k)) acc := by
    intro acc l
    induction l generalizing acc with
    | nil => exact le_rfl
    | cons k l ih => exact (le_max_left acc _).trans (ih _)
  exact (Nat.le_add_left _ _).trans ((le_max_right _ _).trans (go _ js))

theorem maxStageDeg_tail_le (port j : ℕ) (js : List ℕ) :
    maxStageDeg port js ≤ maxStageDeg port (j :: js) := by
  have go : ∀ (a b : ℕ) (l : List ℕ), a ≤ b →
      l.foldl (fun acc k => max acc (quarter (2 ^ k) + 2 ^ k)) a ≤
      l.foldl (fun acc k => max acc (quarter (2 ^ k) + 2 ^ k)) b := by
    intro a b l hab
    induction l generalizing a b with
    | nil => exact hab
    | cons k l ih => exact ih _ _ (max_le_max_right _ hab)
  exact go _ _ js (le_max_left ..)

/-- Stage width bound across a shrinking history: each step multiplies `W + 1` by
`S.fieldFactor + 1`. -/
theorem NativeOwnerSchedule.SelectedShrinks.widthAt_add_one_le {K : Type} [Field K]
    {S : ShrinkGrid K} {port suffix : ℕ} :
    ∀ {js : List ℕ} {n : ℕ} {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      {hist : ShrinkVertexHistory port suffix js A C} {N : A.Network K} {M : C.Network K}
      {words : PayloadTape (guessRows port suffix js n)}
      (sel : SelectedShrinks S port suffix hist N M words) {W : ℕ}
      (_ : ∀ a, N.width a ≤ W) (s a : ℕ),
      sel.widthAt s a + 1 ≤ (S.fieldFactor + 1) ^ js.length * (W + 1)
  | [], _, _, _, _, N, _, _, .nil .., W, hW, s, a => by
    simp only [SelectedShrinks.widthAt, List.length_nil, pow_zero, one_mul]
    split_ifs
    · unfold widthNum
      cases decodeArc _ _ _ a with
      | none => simp
      | some arc => simp [Nat.succ_le_succ (hW arc)]
    · omega
  | j :: js, n, A, C, _, N, M, words,
      .cons (step := step) term order layout grid stored later, W, hW, s, a => by
    have hstep : ∀ arc, (step.outputNumbering.network term.network).width arc ≤
        (W + 1) * S.fieldFactor := by
      intro arc
      change step.geometry.paddedWidth term.width (step.outputNumbering.edges.symm arc) ≤ _
      have htw : term.width = fun m => (grid.choice m).width := funext grid.width_eq
      rw [htw]
      exact S.paddedField_le term.order (step.inputNetwork N).width
        (fun d => hW _) step.layout grid.direction grid.choice (step.outputNumbering.edges.symm arc)
    have hpos : 1 ≤ (S.fieldFactor + 1) * (W + 1) :=
      Nat.mul_pos (Nat.succ_pos S.fieldFactor) (Nat.succ_pos W)
    have hW1 : ∀ arc, (step.outputNumbering.network term.network).width arc ≤
        (S.fieldFactor + 1) * (W + 1) - 1 := by
      intro arc
      have h1 := hstep arc
      have h2 : (W + 1) * S.fieldFactor + (W + 1) = (S.fieldFactor + 1) * (W + 1) := by ring
      omega
    rcases s with _ | s
    · change widthNum N a + 1 ≤ _
      have h0 : widthNum N a + 1 ≤ W + 1 := by
        unfold widthNum
        cases decodeArc _ _ _ a with
        | none => simp
        | some arc =>
          simp only [Option.map_some, Option.getD_some]
          exact Nat.succ_le_succ (hW arc)
      have hpow : 1 ≤ (S.fieldFactor + 1) ^ (j :: js).length := Nat.one_le_pow _ _ (by omega)
      calc widthNum N a + 1 ≤ W + 1 := h0
        _ = 1 * (W + 1) := (one_mul _).symm
        _ ≤ (S.fieldFactor + 1) ^ (j :: js).length * (W + 1) := Nat.mul_le_mul_right _ hpow
    · change later.widthAt s a + 1 ≤ (S.fieldFactor + 1) ^ (js.length + 1) * (W + 1)
      have ih := widthAt_add_one_le later hW1 s a
      rw [Nat.sub_add_cancel hpos] at ih
      calc later.widthAt s a + 1
          ≤ (S.fieldFactor + 1) ^ js.length * ((S.fieldFactor + 1) * (W + 1)) := ih
        _ = (S.fieldFactor + 1) ^ (js.length + 1) * (W + 1) := by ring

theorem BlockTables.fieldGrowth_pos {K D : Type} [Field K] [Fintype D]
    (T : BlockTables K D) : 1 ≤ T.fieldGrowth := by
  unfold BlockTables.fieldGrowth
  have h1 : 1 ≤ T.portFieldFactor + 1 := Nat.succ_pos _
  have h2 : 1 ≤ (T.grid.fieldFactor + 1) ^ T.degrees.length := Nat.one_le_pow _ _ (Nat.succ_pos _)
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

/-- Every stage width in a selected iteration is bounded by `B.fieldGrowth ^ k * (W + 1)`. -/
theorem NativeOwnerSchedule.SelectedBlocks.widthAt_add_one_le {K D : Type} [Field K] [Fintype D]
    [DecidableEq D] {B : BlockTables K D} {valid : B.Valid} {r : ℕ} :
    ∀ {k n : ℕ} {A : Level n B.degree (B.inputLanes r k)}
      {F : Level (B.outputBases k n) B.degree r} {history : VertexIteration B r k A F}
      {input : A.Network K} {output : F.Network K} {tape : B.IterationTape r k n}
      (sel : SelectedBlocks valid r history input output tape) {W : ℕ}
      (_ : ∀ a, input.width a ≤ W) (b s a : ℕ),
      sel.widthAt b s a + 1 ≤ B.fieldGrowth ^ k * (W + 1)
  | 0, _, _, _, _, input, _, _, .nil .., W, hW, b, s, a => by
    simp only [SelectedBlocks.widthAt, pow_zero, one_mul]
    split_ifs
    · unfold widthNum
      cases decodeArc _ _ _ a with
      | none => simp
      | some arc => simp [hW arc]
    · omega
  | k + 1, n, A, F, _, input, output, tape,
      .cons (mid := mid) choice words shrinking later, W, hW, b, s, a => by
    have hfg : 1 ≤ B.fieldGrowth := B.fieldGrowth_pos
    rcases b with _ | b
    · change shrinking.widthAt s a + 1 ≤ B.fieldGrowth ^ (k + 1) * (W + 1)
      have hsh := shrinking.widthAt_add_one_le hW s a
      have hle : (B.grid.fieldFactor + 1) ^ B.degrees.length ≤ B.fieldGrowth := by
        unfold BlockTables.fieldGrowth
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hpow : B.fieldGrowth ≤ B.fieldGrowth ^ (k + 1) := by
        simpa using Nat.pow_le_pow_right hfg (Nat.succ_pos k)
      exact hsh.trans (Nat.mul_le_mul_right _ (hle.trans hpow))
    · change later.widthAt b s a + 1 ≤ B.fieldGrowth ^ (k + 1) * (W + 1)
      have hW1 : ∀ arc, mid.width arc ≤ B.fieldGrowth * (W + 1) - 1 := fun arc => by
        have h := choice.growth W hW arc
        omega
      have hpos : 1 ≤ B.fieldGrowth * (W + 1) :=
        Nat.mul_le_mul hfg (Nat.succ_pos W)
      have ih := widthAt_add_one_le later hW1 b s a
      rw [Nat.sub_add_cancel hpos] at ih
      calc later.widthAt b s a + 1
          ≤ B.fieldGrowth ^ k * (B.fieldGrowth * (W + 1)) := ih
        _ = B.fieldGrowth ^ (k + 1) * (W + 1) := by ring

theorem NativeOwnerSchedule.SelectedBlocks.widthAt_le {K D : Type} [Field K] [Fintype D]
    [DecidableEq D] {B : BlockTables K D} {valid : B.Valid} {r k n : ℕ}
    {A : Level n B.degree (B.inputLanes r k)} {F : Level (B.outputBases k n) B.degree r}
    {history : VertexIteration B r k A F} {input : A.Network K} {output : F.Network K}
    {tape : B.IterationTape r k n} (sel : SelectedBlocks valid r history input output tape)
    {W : ℕ} (hW : ∀ a, input.width a ≤ W) (b s a : ℕ) :
    sel.widthAt b s a ≤ B.fieldGrowth ^ k * (W + 1) :=
  Nat.le_of_succ_le (sel.widthAt_add_one_le hW b s a)

/-- Every word in a tape satisfying `TapeFits` is strictly below
`2 ^ (stageBits T Wd + k * growthBits T)`. -/
theorem tapeWord_lt_of_tapeFits {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} {v : T.Valid} {e : D ≃ Fin (Fintype.card D)} {r : ℕ} :
    ∀ {k n Wd : ℕ} {tape : T.IterationTape r k n},
      TapeFits v e r k n Wd tape →
      ∀ q : T.IterationWord r k n,
        tapeWord v e tape q < 2 ^ (stageBits T Wd + k * growthBits T)
  | 0, _, _, _, _, q => (q : Empty).elim
  | k + 1, n, Wd, tape, hfits, .inl i => by
    have h1 : visitOrder v e (T.inputLanes r k) n tape.1 i < 2 ^ stageBits T Wd := hfits.1 i
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  | k + 1, n, Wd, tape, hfits, .inr q => by
    have ih := tapeWord_lt_of_tapeFits hfits.2 q
    have hsb := stageBits_next T Wd
    have hexp : stageBits T (T.fieldGrowth * (Wd + 1)) + k * growthBits T ≤
        stageBits T Wd + (k + 1) * growthBits T := by
      have hmul : (k + 1) * growthBits T = growthBits T + k * growthBits T := by ring
      omega
    exact ih.trans_le (Nat.pow_le_pow_right (by decide) hexp)

/-- Bit length of any word position list `wordPos` is at most
`stageBits T Wd + k * growthBits T`. -/
theorem length_wordBits_le {K D : Type} [Fintype D] (T : BlockTables K D) {r : ℕ} :
    ∀ {k n Wd : ℕ} (q : T.IterationWord r k n),
      (T.wordBits Wd q).length ≤ stageBits T Wd + k * growthBits T
  | 0, _, _, q => (q : Empty).elim
  | k + 1, _, Wd, .inl _ => by
    simp only [BlockTables.wordBits, List.length_ofFn]
    exact Nat.le_add_right _ _
  | k + 1, _, Wd, .inr q => by
    simp only [BlockTables.wordBits, List.length_map]
    have ih := length_wordBits_le T q (Wd := T.fieldGrowth * (Wd + 1))
    have hsb := stageBits_next T Wd
    have hmul : (k + 1) * growthBits T = growthBits T + k * growthBits T := by ring
    omega

theorem length_wordPos_le {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {T : BlockTables K D} (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r k n : ℕ}
    (L : Level n T.degree (T.inputLanes r k)) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) (q : T.IterationWord r k n) :
    (BlockTables.wordPos v e L Wd x q).length ≤ stageBits T Wd + k * growthBits T := by
  simp only [BlockTables.wordPos, List.length_map]
  exact length_wordBits_le T q

/-! ### Compact register ceiling -/

/-- Constant multiplier (depending only on `T` and `D`) bounding every intermediate register value
in `compileQuantities` and `compileDepartureWidths`. -/
def qtyValFactor {K D : Type} [Fintype D] (T : BlockTables K D) : ℕ :=
  (maxStageDeg T.port T.degrees + 2 ^ T.port + 1) *
    (T.grid.power * (T.grid.resolution + 1) + T.power * (T.resolution + 1) + 2)

/-- Uniform register-value ceiling for `compileQuantities` and `compileDepartureWidths`. -/
def qtyCeiling {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (k W Wd : ℕ) : ℕ :=
  qtyValFactor T * (T.fieldGrowth ^ k * (W + 1) + 2 ^ (stageBits T Wd + k * growthBits T) + 1)

private theorem max_le_qtyCeiling {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (k W Wd : ℕ) :
    max (T.fieldGrowth ^ k * (W + 1)) (2 ^ (stageBits T Wd + k * growthBits T)) ≤
      qtyCeiling T k W Wd := by
  have hpos : 1 ≤ qtyValFactor T := by
    unfold qtyValFactor
    exact Nat.mul_pos (Nat.succ_pos _) (by omega)
  unfold qtyCeiling
  exact (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hpos))

/-! ### Shrinking motif & arc-width compact emitters -/

namespace ShrinkVertexStep

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-- The numbered input arc corresponding to thick AB component `i` of motif `m`. -/
def motifAbArc (m : step.geometry.Motif) (i : Fin (quarter (2 ^ j))) :
    Arc n (2 ^ j) (shrinkBits j r) :=
  let O := relativeBundleOrder step.geometry
  (inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute).edges.symm
    (O.abArc (O.motifOrder.symm m).1 i)

/-- The numbered input arc corresponding to the CD wire of motif `m`. -/
def motifCdArc (m : step.geometry.Motif) : Arc n (2 ^ j) (shrinkBits j r) :=
  let O := relativeBundleOrder step.geometry
  let bi := O.motifOrder.symm m
  (inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute).edges.symm
    (O.cdArc bi.1 bi.2)

theorem demandAt_ab_eq {K : Type} [Field K] (N : A.Network K) (m : step.geometry.Motif) :
    (relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m .ab =
      Fin.balancedBlockSize
        (∑ i : Fin (quarter (2 ^ j)), N.width (step.motifAbArc m i))
        (3 * quarter (2 ^ j)) ((relativeBundleOrder step.geometry).motifOrder.symm m).2 := by
  rfl

theorem demandAt_cd_eq {K : Type} [Field K] (N : A.Network K) (m : step.geometry.Motif) :
    (relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m .cd =
      N.width (step.motifCdArc m) := by
  rfl

theorem demandDart_motifAbArc (m : step.geometry.Motif) (i : Fin (quarter (2 ^ j))) :
    (relativeBundleOrder step.geometry).DemandDart m
      ((inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute).edges
        (step.motifAbArc m i)) := by
  rw [motifAbArc, Equiv.apply_symm_apply]
  exact Or.inl ⟨i, rfl⟩

theorem demandDart_motifCdArc (m : step.geometry.Motif) :
    (relativeBundleOrder step.geometry).DemandDart m
      ((inputNumbering A step.geometry (readShrinkLane j r) step.inputRoute).edges
        (step.motifCdArc m)) := by
  rw [motifCdArc, Equiv.apply_symm_apply]
  exact Or.inr rfl

theorem term_width_eq_grid {K : Type} [Field K] (S : ShrinkGrid K) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (m : step.geometry.Motif) (e : Supply) :
    term.width m e =
      gridCopies ((relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m)
        S.resolution S.power * S.power + ((grid.choice m).val e).val := by
  rw [grid.width_eq m, AdmittedPayload.width]
  exact congrArg (fun O : step.geometry.BundleOrder =>
    gridCopies (O.demandAt (step.inputNetwork N).width m) S.resolution S.power * S.power +
      ((grid.choice m).val e).val) horder

/-- Local width bounds for the three registers emitted for one shrinking motif. -/
structure MotifBounds {K : Type} [Field K] (S : ShrinkGrid K) (N : A.Network K)
    (m : step.geometry.Motif) (W : ℕ) : Prop where
  total : (∑ i, N.width (step.motifAbArc m i)) ≤ quarter (2 ^ j) * W
  ab : (relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m .ab ≤
    quarter (2 ^ j) * W
  copies : gridCopies ((relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m)
    S.resolution S.power ≤ quarter (2 ^ j) * W + W + 1

/-- Only the AB bundle and the CD wire of this motif need a width bound. -/
theorem motifBounds {K : Type} [Field K] (S : ShrinkGrid K) (N : A.Network K)
    (m : step.geometry.Motif) {W : ℕ}
    (hab : ∀ i, N.width (step.motifAbArc m i) ≤ W) (hcd : N.width (step.motifCdArc m) ≤ W) :
    step.MotifBounds S N m W := by
  have htotal : (∑ i, N.width (step.motifAbArc m i)) ≤ quarter (2 ^ j) * W := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hab i)
  have hpart : (relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m .ab ≤
      quarter (2 ^ j) * W := by
    rw [step.demandAt_ab_eq N m]
    let i := ((relativeBundleOrder step.geometry).motifOrder.symm m).2
    exact (Nat.le_add_left ..).trans (((Packing.offset_add_le_sum _ id i).trans_eq
      (Fin.sum_balancedBlockSize _ i.pos)).trans htotal)
  refine ⟨htotal, hpart, Nat.succ_le_succ ((Nat.div_le_self _ _).trans (max_le
    (hpart.trans (Nat.le_add_right ..)) ?_))⟩
  rw [step.demandAt_cd_eq N m]
  exact hcd.trans (Nat.le_add_left ..)

variable {step} in
/-- Grid copies and the payload word together bound each supply width. -/
theorem MotifBounds.width {K : Type} [Field K] {S : ShrinkGrid K} {N : A.Network K}
    {m : step.geometry.Motif} {W WordMax : ℕ} (h : step.MotifBounds S N m W)
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))}
    (horder : term.order = relativeBundleOrder step.geometry)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term) {e : Supply}
    (hword : ((grid.choice m).val e).val ≤ WordMax) :
    term.width m e ≤ (quarter (2 ^ j) * W + W + 1) * (S.power + 1) + WordMax := by
  rw [step.term_width_eq_grid S N term horder grid]
  exact Nat.add_le_add (Nat.mul_le_mul h.copies (Nat.le_succ _)) hword

/-- Result of emitting a shrinking motif's demand and copy count. -/
structure MotifDemandRegs where
  abTotalReg : ℕ
  demAbReg : ℕ
  demCdReg : ℕ
  copiesReg : ℕ
  prog : List CompactReg

/-- Emit `abTotal`, `demAb`, and `copies` for shrinking motif `m` using input-arc register map
`inReg`. Appends exactly 3 instructions (`sum`, `balanced`, `gridCopies`). -/
def emitMotifDemand (res power : ℕ) (m : step.geometry.Motif)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (prog : List CompactReg) : MotifDemandRegs :=
  let bi := (relativeBundleOrder step.geometry).motifOrder.symm m
  let abRegs := List.ofFn fun i : Fin (quarter (2 ^ j)) => inReg (step.motifAbArc m i)
  let (rTot, p1) := emitReg prog (.sum abRegs)
  let (rAb, p2) := emitReg p1 (.balanced rTot (3 * quarter (2 ^ j)) bi.2.val)
  let rCd := inReg (step.motifCdArc m)
  let (rCop, p3) := emitReg p2 (.gridCopies [rAb, rCd] (power * res))
  ⟨rTot, rAb, rCd, rCop, p3⟩

theorem emitMotifDemand_prefix (res power : ℕ) (m : step.geometry.Motif)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (prog : List CompactReg) :
    prog <+: (step.emitMotifDemand res power m inReg prog).prog :=
  (emitReg_prefix ..).trans ((emitReg_prefix ..).trans (emitReg_prefix ..))

theorem emitMotifDemand_length (res power : ℕ) (m : step.geometry.Motif)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (prog : List CompactReg) :
    (step.emitMotifDemand res power m inReg prog).prog.length = prog.length + 3 := by
  simp [emitMotifDemand, emitReg]

theorem emitMotifDemand_sound {K : Type} [Field K] (S : ShrinkGrid K) (N : A.Network K)
    (m : step.geometry.Motif) (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    {bound Wmax : ℕ} {input : List Bool} {prog : List CompactReg}
    (hinAb : ∀ i, inReg (step.motifAbArc m i) < prog.length ∧
      (runCompactRegs bound input prog).getD (inReg (step.motifAbArc m i)) 0 =
        N.width (step.motifAbArc m i) ∧ N.width (step.motifAbArc m i) ≤ Wmax)
    (hinCd : inReg (step.motifCdArc m) < prog.length ∧
      (runCompactRegs bound input prog).getD (inReg (step.motifCdArc m)) 0 =
        N.width (step.motifCdArc m) ∧ N.width (step.motifCdArc m) ≤ Wmax)
    (hbd : quarter (2 ^ j) * Wmax + Wmax + 1 ≤ bound) :
    let res := step.emitMotifDemand S.resolution S.power m inReg prog
    let regs := runCompactRegs bound input res.prog
    res.abTotalReg < res.prog.length ∧
    res.demAbReg < res.prog.length ∧
    res.demCdReg < res.prog.length ∧
    res.copiesReg < res.prog.length ∧
    regs.getD res.abTotalReg 0 =
      ∑ i : Fin (quarter (2 ^ j)), N.width (step.motifAbArc m i) ∧
    regs.getD res.demAbReg 0 =
      (relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m .ab ∧
    regs.getD res.demCdReg 0 =
      (relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m .cd ∧
    regs.getD res.copiesReg 0 =
      gridCopies ((relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m)
        S.resolution S.power := by
  dsimp only [emitMotifDemand, emitReg]
  set bi := (relativeBundleOrder step.geometry).motifOrder.symm m
  set abRegs := List.ofFn fun i : Fin (quarter (2 ^ j)) => inReg (step.motifAbArc m i)
  set p1 := prog ++ [.sum abRegs]
  set p2 := p1 ++ [.balanced prog.length (3 * quarter (2 ^ j)) bi.2.val]
  set p3 := p2 ++ [.gridCopies [p1.length, inReg (step.motifCdArc m)] (S.power * S.resolution)]
  have htotVal : (CompactReg.sum abRegs).evalRaw input (runCompactRegs bound input prog) =
      ∑ i : Fin (quarter (2 ^ j)), N.width (step.motifAbArc m i) := by
    simp only [CompactReg.evalRaw, abRegs, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    exact Finset.sum_congr rfl fun i _ => (hinAb i).2.1
  have hsize := step.motifBounds S N m (fun i => (hinAb i).2.2) hinCd.2.2
  have htotal : quarter (2 ^ j) * Wmax ≤ bound := by omega
  have hp1_tot : (runCompactRegs bound input p1).getD prog.length 0 =
      ∑ i : Fin (quarter (2 ^ j)), N.width (step.motifAbArc m i) :=
    getD_runCompactRegs_append_last htotVal (hsize.total.trans htotal)
  have habVal : (CompactReg.balanced prog.length (3 * quarter (2 ^ j)) bi.2.val).evalRaw input
      (runCompactRegs bound input p1) =
      (relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m .ab := by
    dsimp only [CompactReg.evalRaw]
    rw [hp1_tot, step.demandAt_ab_eq N m]
    rfl
  have hp2_ab : (runCompactRegs bound input p2).getD p1.length 0 =
      (relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m .ab :=
    getD_runCompactRegs_append_last habVal (hsize.ab.trans htotal)
  have hpref_02 : prog <+: p2 := (List.prefix_append prog _).trans (List.prefix_append p1 _)
  have hpref_13 : p1 <+: p3 := (List.prefix_append p1 _).trans (List.prefix_append p2 _)
  have hpref_23 : p2 <+: p3 := List.prefix_append p2 _
  have hp2_cd : (runCompactRegs bound input p2).getD (inReg (step.motifCdArc m)) 0 =
      (relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m .cd := by
    rw [getD_runCompactRegs_of_prefix hpref_02 hinCd.1, hinCd.2.1, step.demandAt_cd_eq N m]
  have hcopVal :
      (CompactReg.gridCopies [p1.length, inReg (step.motifCdArc m)]
          (S.power * S.resolution)).evalRaw input (runCompactRegs bound input p2) =
        gridCopies ((relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m)
          S.resolution S.power := by
    simp only [CompactReg.evalRaw, List.map_cons, List.map_nil, hp2_ab, hp2_cd, listMax_pair,
      gridCopies, WireEnergyGrid.copies]
  have hp3_cop : (runCompactRegs bound input p3).getD p2.length 0 =
      gridCopies ((relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m)
        S.resolution S.power :=
    getD_runCompactRegs_append_last hcopVal (hsize.copies.trans hbd)
  refine ⟨by simp [p3, p2, p1], by simp [p3, p2, p1],
    hinCd.1.trans (by simp [p3, p2, p1]), by simp [p3], ?_, ?_, ?_, hp3_cop⟩
  · rw [getD_runCompactRegs_of_prefix hpref_13 (by simp [p1]), hp1_tot]
  · rw [getD_runCompactRegs_of_prefix hpref_23 (by simp [p2]), hp2_ab]
  · rw [getD_runCompactRegs_of_prefix hpref_23 (hinCd.1.trans (by simp [p2, p1])), hp2_cd]

/-- Emit a single shrinking output arc's width (appends at most 5 registers). -/
def emitArcWidth (res power : ℕ) (arc : Arc (n * 2 ^ tagBits (2 ^ j)) out r)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    (payReg : step.geometry.Motif → Supply → ℕ)
    (prog : List CompactReg) : ℕ × List CompactReg :=
  match step.outputNumbering.edges.symm arc with
  | .inr _ => emitReg prog (.const 0)
  | .inl ⟨e, m, idx⟩ =>
    let d := step.emitMotifDemand res power m inReg prog
    let (rSup, p1) := emitReg d.prog (.linear d.copiesReg power (payReg m e))
    emitReg p1 (.balanced rSup (keptCount (2 ^ j) out step.layout e) idx.val)

theorem emitArcWidth_prefix (res power : ℕ) (arc : Arc (n * 2 ^ tagBits (2 ^ j)) out r)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    (payReg : step.geometry.Motif → Supply → ℕ) (prog : List CompactReg) :
    prog <+: (step.emitArcWidth res power arc inReg payReg prog).2 := by
  unfold emitArcWidth
  cases step.outputNumbering.edges.symm arc with
  | inr _ => exact emitReg_prefix ..
  | inl s =>
    rcases s with ⟨e, m, idx⟩
    exact (step.emitMotifDemand_prefix ..).trans ((emitReg_prefix ..).trans (emitReg_prefix ..))

theorem emitArcWidth_lt (res power : ℕ) (arc : Arc (n * 2 ^ tagBits (2 ^ j)) out r)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    (payReg : step.geometry.Motif → Supply → ℕ) (prog : List CompactReg) :
    (step.emitArcWidth res power arc inReg payReg prog).1 <
      (step.emitArcWidth res power arc inReg payReg prog).2.length := by
  unfold emitArcWidth
  cases step.outputNumbering.edges.symm arc with
  | inr _ => exact emitReg_lt ..
  | inl s =>
    rcases s with ⟨e, m, idx⟩
    exact emitReg_lt ..

theorem emitArcWidth_length_le (res power : ℕ) (arc : Arc (n * 2 ^ tagBits (2 ^ j)) out r)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    (payReg : step.geometry.Motif → Supply → ℕ) (prog : List CompactReg) :
    (step.emitArcWidth res power arc inReg payReg prog).2.length ≤ prog.length + 5 := by
  unfold emitArcWidth
  cases step.outputNumbering.edges.symm arc with
  | inr _ => simp [emitReg]
  | inl s =>
    rcases s with ⟨e, m, idx⟩
    simp only [emitReg, List.length_append, List.length_singleton,
      step.emitMotifDemand_length]
    omega

theorem emitArcWidth_sound {K : Type} [Field K] (S : ShrinkGrid K) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (arc : Arc (n * 2 ^ tagBits (2 ^ j)) out r)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    (payReg : step.geometry.Motif → Supply → ℕ)
    {bound Wmax WordMax : ℕ} {input : List Bool} {prog : List CompactReg}
    (hin : ∀ a, step.DemandOf arc a →
      inReg a < prog.length ∧
      (runCompactRegs bound input prog).getD (inReg a) 0 = N.width a ∧ N.width a ≤ Wmax)
    (hpay : ∀ e m idx, step.outputNumbering.edges.symm arc = .inl ⟨e, m, idx⟩ →
      payReg m e < prog.length ∧
      (runCompactRegs bound input prog).getD (payReg m e) 0 = ((grid.choice m).val e).val ∧
      ((grid.choice m).val e).val ≤ WordMax)
    (hbd : (quarter (2 ^ j) * Wmax + Wmax + 1) * (S.power + 1) + WordMax ≤ bound) :
    let res := step.emitArcWidth S.resolution S.power arc inReg payReg prog
    (runCompactRegs bound input res.2).getD res.1 0 =
      (step.outputNumbering.network term.network).width arc := by
  dsimp only [emitArcWidth]
  cases hedge : step.outputNumbering.edges.symm arc with
  | inr pad =>
    change (runCompactRegs bound input (prog ++ [.const 0])).getD prog.length 0 =
      step.geometry.paddedWidth term.width (step.outputNumbering.edges.symm arc)
    rw [hedge]
    exact getD_runCompactRegs_append_last rfl (Nat.zero_le bound)
  | inl s =>
    rcases s with ⟨e, m, idx⟩
    have hbd1 : quarter (2 ^ j) * Wmax + Wmax + 1 ≤ bound := by
      have h1 : quarter (2 ^ j) * Wmax + Wmax + 1 ≤
          (quarter (2 ^ j) * Wmax + Wmax + 1) * (S.power + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos S.power)
      omega
    have hab (i) := hin (step.motifAbArc m i) ⟨e, m, idx, hedge, step.demandDart_motifAbArc m i⟩
    have hcd := hin (step.motifCdArc m) ⟨e, m, idx, hedge, step.demandDart_motifCdArc m⟩
    have hdem := step.emitMotifDemand_sound S N m inReg hab hcd hbd1
    set d := step.emitMotifDemand S.resolution S.power m inReg prog
    have hpay' := hpay e m idx hedge
    have hpay_d : (runCompactRegs bound input d.prog).getD (payReg m e) 0 =
        ((grid.choice m).val e).val := by
      rw [getD_runCompactRegs_of_prefix (step.emitMotifDemand_prefix ..) hpay'.1, hpay'.2.1]
    have hsupVal : (CompactReg.linear d.copiesReg S.power (payReg m e)).evalRaw input
        (runCompactRegs bound input d.prog) = term.width m e := by
      dsimp only [CompactReg.evalRaw]
      rw [hdem.2.2.2.2.2.2.2, hpay_d, step.term_width_eq_grid S N term horder grid]
    have hsize := step.motifBounds S N m (fun i => (hab i).2.2) hcd.2.2
    have hsupLe := (hsize.width horder grid hpay'.2.2).trans hbd
    set p1 := d.prog ++ [.linear d.copiesReg S.power (payReg m e)]
    have hp1_sup : (runCompactRegs bound input p1).getD d.prog.length 0 = term.width m e :=
      getD_runCompactRegs_append_last hsupVal hsupLe
    have harcVal : (CompactReg.balanced d.prog.length (keptCount (2 ^ j) out step.layout e)
        idx.val).evalRaw input (runCompactRegs bound input p1) =
        (step.outputNumbering.network term.network).width arc := by
      dsimp only [CompactReg.evalRaw]
      rw [hp1_sup]
      change Fin.balancedBlockSize (term.width m e) (keptCount (2 ^ j) out step.layout e) idx =
        step.geometry.paddedWidth term.width (step.outputNumbering.edges.symm arc)
      rw [hedge]
      rfl
    have harcLe : (step.outputNumbering.network term.network).width arc ≤ term.width m e := by
      change step.geometry.paddedWidth term.width (step.outputNumbering.edges.symm arc) ≤ _
      rw [hedge]
      exact (Finset.single_le_sum (f := Fin.balancedBlockSize (term.width m e)
          (keptCount (2 ^ j) out step.layout e))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ idx)).trans_eq
        (Fin.sum_balancedBlockSize (term.width m e) idx.pos)
    exact getD_runCompactRegs_append_last harcVal (harcLe.trans hsupLe)

end ShrinkVertexStep

/-! ### Refresh region & restored arc-width compact emitters -/

namespace RefreshNumbering

/-- The pre-refresh arc whose width is `(plan L N).blockWidth y a`. -/
def planTieArc {n p r : ℕ} (L : Level n (2 ^ p) (p + r)) (y : Fin n × BitString r) :
    RefreshTie (Fin (2 ^ p)) → Arc n (2 ^ p) (p + r)
  | (t, j, k) =>
    if t = 0 then (input L).edges.symm ((y, k), j)
    else
      let e := (base L).symm (y, k)
      (input L).edges.symm (e, (arrival L e).symm j)

theorem blockWidth_eq_planTieArc {K : Type} {n p r : ℕ} (L : Level n (2 ^ p) (p + r))
    (N : L.Network K) (y : Fin n × BitString r) (a : RefreshTie (Fin (2 ^ p))) :
    (plan L N).blockWidth y a = N.width (planTieArc L y a) := by
  rcases a with ⟨t, j, k⟩
  dsimp only [BundlePlan.blockWidth, planTieArc, plan]
  split_ifs <;> rfl

/-- A refresh tie reads a pre-refresh arc entering or leaving its own region. -/
theorem planTieArc_incident {n p r : ℕ} (L : Level n (2 ^ p) (p + r))
    (y : Fin n × BitString r) (a : RefreshTie (Fin (2 ^ p))) :
    ((input L).edges (planTieArc L y a)).1.1 = y ∨
      (base L ((input L).edges (planTieArc L y a)).1).1 = y := by
  rcases a with ⟨t, j, k⟩
  dsimp only [planTieArc]
  split_ifs <;> simp

/-- The number of grid copies is at most one more than the largest incident width. -/
theorem regionCopies_le {K : Type} {n p r Wmax : ℕ} (L : Level n (2 ^ p) (p + r))
    (N : L.Network K) (res power : ℕ) (y : Fin n × BitString r)
    (hw : ∀ a, N.width (planTieArc L y a) ≤ Wmax) :
    WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth y)) res power ≤ Wmax + 1 := by
  refine Nat.succ_le_succ ((Nat.div_le_self _ _).trans (Finset.sup_le fun a _ => ?_))
  rw [blockWidth_eq_planTieArc]
  exact hw a

theorem planTieArc_mem_regionArcs {D : Type} {port d₀ pad suffix n : ℕ}
    {ports : RotationMap (Fin (2 ^ port)) D} {hn : 2 ≤ 2 ^ port}
    {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀} {js : List ℕ}
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
    {F : Level (beforeRefresh js n * 2 ^ port) d₀ suffix}
    (block : BlockVertexHistory ports hn nl slots js A F)
    (y : Fin (beforeRefresh js n) × BitString suffix) (a : RefreshTie (Fin (2 ^ port))) :
    planTieArc block.middle y a ∈ block.regionArcs y := by
  exact planTieArc_incident block.middle y a

/-- Emit the copy count of refresh region `y` in 1 register (`gridCopies`). -/
def emitRegionCopies {n p r : ℕ} (L : Level n (2 ^ p) (p + r)) (res power : ℕ)
    (y : Fin n × BitString r) (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (prog : List CompactReg) : ℕ × List CompactReg :=
  let tieRegs := (tieEnum p).map fun a => midReg (planTieArc L y a)
  emitReg prog (.gridCopies tieRegs (power * res))

theorem emitRegionCopies_sound {K : Type} {n p r : ℕ} (L : Level n (2 ^ p) (p + r))
    (N : L.Network K) (res power : ℕ) (y : Fin n × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    {bound Wmax : ℕ} {input : List Bool} {prog : List CompactReg}
    (hmid : ∀ a : RefreshTie (Fin (2 ^ p)),
      midReg (planTieArc L y a) < prog.length ∧
      (runCompactRegs bound input prog).getD (midReg (planTieArc L y a)) 0 =
        N.width (planTieArc L y a) ∧ N.width (planTieArc L y a) ≤ Wmax)
    (hbd : Wmax + 1 ≤ bound) :
    let r := emitRegionCopies L res power y midReg prog
    (runCompactRegs bound input r.2).getD r.1 0 =
      WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth y)) res power := by
  dsimp only [emitRegionCopies]
  have heval : (CompactReg.gridCopies
      ((tieEnum p).map fun a => midReg (planTieArc L y a)) (power * res)).evalRaw input
      (runCompactRegs bound input prog) =
      WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth y)) res power := by
    dsimp only [CompactReg.evalRaw, WireEnergyGrid.copies]
    rw [List.map_map]
    have hcongr : (tieEnum p).map
        ((fun r => (runCompactRegs bound input prog).getD r 0) ∘
          fun a => midReg (planTieArc L y a)) =
        (tieEnum p).map ((plan L N).blockWidth y) :=
      List.map_congr_left fun a _ =>
        (hmid a).2.1.trans (blockWidth_eq_planTieArc L N y a).symm
    rw [hcongr, listMax_map_eq_sup (mem_tieEnum p)]
  have hle := regionCopies_le L N res power y (fun a => (hmid a).2.2)
  exact getD_runCompactRegs_append_last heval (hle.trans hbd)

/-- Emit the restored width of a refresh output arc `arc` (appends at most 2 registers). -/
def emitRestoredArcWidth {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power : ℕ) (arc : Arc (n * 2 ^ p) d₀ r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : (Fin n × BitString r) → Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) : ℕ × List CompactReg :=
  match (output L ports hn nl slots).edges.symm arc with
  | ((y, portIdx), .inl ()) =>
    let extRegs := List.ofFn fun k : Fin (2 ^ p) =>
      midReg ((input L).edges.symm ((y, portIdx), k))
    emitReg prog (.sum extRegs)
  | ((y, portIdx), .inr (.inl dir)) =>
    let (rCop, p1) := emitRegionCopies L res power y midReg prog
    emitReg p1 (.linear rCop power (refWordReg y portIdx dir))
  | (_, .inr (.inr _)) =>
    emitReg prog (.const 0)

theorem emitRestoredArcWidth_prefix {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power : ℕ) (arc : Arc (n * 2 ^ p) d₀ r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : (Fin n × BitString r) → Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) :
    prog <+: (emitRestoredArcWidth L ports hn nl slots res power arc midReg refWordReg prog).2 := by
  unfold emitRestoredArcWidth
  cases (output L ports hn nl slots).edges.symm arc with
  | mk vp s =>
    rcases s with ⟨⟩ | dir | pad
    · exact emitReg_prefix ..
    · exact (emitReg_prefix ..).trans (emitReg_prefix ..)
    · exact emitReg_prefix ..

theorem emitRestoredArcWidth_lt {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power : ℕ) (arc : Arc (n * 2 ^ p) d₀ r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : (Fin n × BitString r) → Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) :
    (emitRestoredArcWidth L ports hn nl slots res power arc midReg refWordReg prog).1 <
      (emitRestoredArcWidth L ports hn nl slots res power arc midReg refWordReg prog).2.length := by
  unfold emitRestoredArcWidth
  cases (output L ports hn nl slots).edges.symm arc with
  | mk vp s =>
    rcases s with ⟨⟩ | dir | pad <;> exact emitReg_lt ..

theorem emitRestoredArcWidth_length_le {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power : ℕ) (arc : Arc (n * 2 ^ p) d₀ r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : (Fin n × BitString r) → Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) :
    (emitRestoredArcWidth L ports hn nl slots res power arc midReg refWordReg prog).2.length ≤
      prog.length + 2 := by
  unfold emitRestoredArcWidth
  cases (output L ports hn nl slots).edges.symm arc with
  | mk vp s =>
    rcases s with ⟨⟩ | dir | pad
    · simp [emitReg]
    · simp [emitRegionCopies, emitReg]
    · simp [emitReg]

theorem emitRestoredArcWidth_sound {K D : Type} [Field K] [Fintype D]
    {n p r d₀ pad : ℕ} (L : Level n (2 ^ p) (p + r)) (N : L.Network K)
    (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    {res power : ℕ} {rate : ℚ} {C : ℕ}
    (term : (plan L N).PortTerm (G := ports) (K := K))
    (indexed : term.IndexedPayload d₀ res power rate C)
    (arc : Arc (n * 2 ^ p) d₀ r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : (Fin n × BitString r) → Fin (2 ^ p) → D → ℕ)
    {bound Wmax WordMax : ℕ} {inp : List Bool} {prog : List CompactReg}
    (hmid : ∀ a : Arc n (2 ^ p) (p + r),
      ((input L).edges a).1.1 = ((output L ports hn nl slots).edges.symm arc).1.1 ∨
        (base L ((input L).edges a).1).1 = ((output L ports hn nl slots).edges.symm arc).1.1 →
      midReg a < prog.length ∧
      (runCompactRegs bound inp prog).getD (midReg a) 0 = N.width a ∧ N.width a ≤ Wmax)
    (href : ∀ portIdx dir,
      refWordReg ((output L ports hn nl slots).edges.symm arc).1.1 portIdx dir < prog.length ∧
      (runCompactRegs bound inp prog).getD
        (refWordReg ((output L ports hn nl slots).edges.symm arc).1.1 portIdx dir) 0 =
        ((indexed.indices ((output L ports hn nl slots).edges.symm arc).1.1).val
          (portIdx, dir)).val ∧
      ((indexed.indices ((output L ports hn nl slots).edges.symm arc).1.1).val
          (portIdx, dir)).val ≤ WordMax)
    (hbd : (2 ^ p + 1) * Wmax + (Wmax + 1) * (power + 1) + WordMax ≤ bound) :
    let res' := emitRestoredArcWidth L ports hn nl slots res power arc midReg refWordReg prog
    (runCompactRegs bound inp res'.2).getD res'.1 0 =
      (termNetwork L N hn nl slots term).width arc := by
  dsimp only [emitRestoredArcWidth]
  cases hedge : (output L ports hn nl slots).edges.symm arc with
  | mk vp s =>
    rcases vp with ⟨y, portIdx⟩
    rcases s with ⟨⟩ | dir | pad
    · have hsum : (CompactReg.sum (List.ofFn fun k : Fin (2 ^ p) =>
          midReg ((input L).edges.symm ((y, portIdx), k)))).evalRaw inp
          (runCompactRegs bound inp prog) =
          (termNetwork L N hn nl slots term).width arc := by
        simp only [CompactReg.evalRaw, List.map_ofFn, List.sum_ofFn, Function.comp_def]
        change (∑ k : Fin (2 ^ p), _) =
          (plan L N).slotWidth term.width ((output L ports hn nl slots).edges.symm arc)
        rw [hedge]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hm := hmid ((input L).edges.symm ((y, portIdx), k))
          (Or.inl (by rw [hedge, Equiv.apply_symm_apply]))
        exact hm.2.1
      have hle : (termNetwork L N hn nl slots term).width arc ≤ 2 ^ p * Wmax := by
        change (plan L N).slotWidth term.width ((output L ports hn nl slots).edges.symm arc) ≤ _
        rw [hedge]
        calc ∑ k : Fin (2 ^ p), (plan L N).width (y, portIdx) k
            ≤ ∑ _ : Fin (2 ^ p), Wmax := Finset.sum_le_sum fun k _ =>
              (hmid ((input L).edges.symm ((y, portIdx), k))
                (Or.inl (by rw [hedge, Equiv.apply_symm_apply]))).2.2
          _ = 2 ^ p * Wmax := by simp
      have hle2 : 2 ^ p * Wmax ≤ (2 ^ p + 1) * Wmax := Nat.mul_le_mul_right Wmax (Nat.le_succ _)
      exact getD_runCompactRegs_append_last hsum (by omega)
    · have htie (a : RefreshTie (Fin (2 ^ p))) :=
        hmid (planTieArc L y a) (by rw [hedge]; exact planTieArc_incident L y a)
      have hbd_cop : Wmax + 1 ≤ bound := by
        have h1 : Wmax + 1 ≤ (Wmax + 1) * (power + 1) :=
          Nat.le_mul_of_pos_right _ (Nat.succ_pos power)
        omega
      have hcop := emitRegionCopies_sound L N res power y midReg htie hbd_cop
      set rCop := emitRegionCopies L res power y midReg prog
      have href' := href portIdx dir
      rw [hedge] at href'
      dsimp only at href'
      have href_p1 : (runCompactRegs bound inp rCop.2).getD (refWordReg y portIdx dir) 0 =
          ((indexed.indices y).val (portIdx, dir)).val := by
        dsimp only [rCop, emitRegionCopies]
        rw [getD_runCompactRegs_of_prefix (emitReg_prefix prog _) href'.1, href'.2.1]
      have hlin : (CompactReg.linear rCop.1 power (refWordReg y portIdx dir)).evalRaw inp
          (runCompactRegs bound inp rCop.2) =
          (termNetwork L N hn nl slots term).width arc := by
        dsimp only [CompactReg.evalRaw]
        rw [hcop, href_p1]
        change _ = (plan L N).slotWidth term.width ((output L ports hn nl slots).edges.symm arc)
        rw [hedge]
        exact (term.width_eq_indexed indexed y (portIdx, dir)).symm
      have hcopLe := regionCopies_le L N res power y (fun a => (htie a).2.2)
      have hle : (termNetwork L N hn nl slots term).width arc ≤ bound := by
        change (plan L N).slotWidth term.width ((output L ports hn nl slots).edges.symm arc) ≤ _
        rw [hedge]
        change term.width y (portIdx, dir) ≤ bound
        rw [term.width_eq_indexed indexed y (portIdx, dir)]
        have := Nat.mul_le_mul_right power hcopLe
        have := href'.2.2
        nlinarith
      exact getD_runCompactRegs_append_last hlin hle
    · change (runCompactRegs bound inp (prog ++ [.const 0])).getD prog.length 0 =
        (plan L N).slotWidth term.width ((output L ports hn nl slots).edges.symm arc)
      rw [hedge]
      exact getD_runCompactRegs_append_last rfl (Nat.zero_le bound)

end RefreshNumbering

/-! ### Compiling `VertexIteration.quantities` and terminal departure widths -/

namespace BlockTables

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {T : BlockTables K D}
  (v : T.Valid) (e : D ≃ Fin (Fintype.card D)) {r : ℕ}

/-- Emit the compact registers for a shrinking width at `(s + 1, a)` inside a `ShrinkVertexHistory`,
reading stage `s` widths via `wReg s` and shrinking payload words via `rowReg`. -/
noncomputable def emitShrinkHistoryWidth {port suffix : ℕ} :
    {js : List ℕ} → {n : ℕ} →
    {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A C →
    (res power : ℕ) → (s a : ℕ) →
    (wReg : ℕ → ℕ → ℕ) →
    (rowReg : Fin (guessRows port suffix js n) → Fin 8 → ℕ) →
    List CompactReg → ℕ × List CompactReg
  | [], _, _, _, .nil _, _, _, _, _, _, _, prog => emitReg prog (.const 0)
  | j :: js, n, _, _, .cons step _, res, power, 0, a, wReg, rowReg, prog =>
    match decodeArc (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js) a with
    | none => emitReg prog (.const 0)
    | some arc =>
      step.emitArcWidth res power arc
        (fun a' => wReg 0 (ShrinkVertexStep.arcNumber _ _ _ a'))
        (fun m sup => rowReg (Fin.castAdd (guessRows port suffix js _) (step.motifAt.symm m))
          (NativeAdmission.supplyOrder.symm sup))
        prog
  | j :: js, n, _, _, .cons _ rest, res, power, s + 1, a, wReg, rowReg, prog =>
    emitShrinkHistoryWidth rest res power s a
      (fun s' a' => wReg (s' + 1) a')
      (fun i c => rowReg (Fin.natAdd (ShrinkVertexStep.bundleCount n j (laneBits port suffix js) *
        (3 * quarter (2 ^ j))) i) c)
      prog

theorem emitShrinkHistoryWidth_prefix {port suffix : ℕ} :
    ∀ {js : List ℕ} {n : ℕ}
      {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      (hist : ShrinkVertexHistory port suffix js A C) (res power s a : ℕ)
      (wReg : ℕ → ℕ → ℕ) (rowReg : Fin (guessRows port suffix js n) → Fin 8 → ℕ)
      (prog : List CompactReg),
      prog <+: (emitShrinkHistoryWidth hist res power s a wReg rowReg prog).2
  | _, _, _, _, .nil _, _, _, _, _, _, _, _ => emitReg_prefix ..
  | _ :: _, _, _, _, .cons step _, _, _, 0, a, _, _, prog => by
    change prog <+: (match decodeArc _ _ _ a with
      | none => emitReg prog (.const 0)
      | some arc => step.emitArcWidth _ _ arc _ _ prog).2
    cases decodeArc _ _ _ a with
    | none => exact emitReg_prefix ..
    | some arc => exact step.emitArcWidth_prefix ..
  | _ :: _, _, _, _, .cons _ rest, _, _, s + 1, a, _, _, _ =>
    emitShrinkHistoryWidth_prefix rest ..

theorem emitShrinkHistoryWidth_lt {port suffix : ℕ} :
    ∀ {js : List ℕ} {n : ℕ}
      {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      (hist : ShrinkVertexHistory port suffix js A C) (res power s a : ℕ)
      (wReg : ℕ → ℕ → ℕ) (rowReg : Fin (guessRows port suffix js n) → Fin 8 → ℕ)
      (prog : List CompactReg),
      (emitShrinkHistoryWidth hist res power s a wReg rowReg prog).1 <
        (emitShrinkHistoryWidth hist res power s a wReg rowReg prog).2.length
  | _, _, _, _, .nil _, _, _, _, _, _, _, _ => emitReg_lt ..
  | _ :: _, _, _, _, .cons step _, _, _, 0, a, _, _, prog => by
    change (match decodeArc _ _ _ a with
      | none => emitReg prog (.const 0)
      | some arc => step.emitArcWidth _ _ arc _ _ prog).1 <
      (match decodeArc _ _ _ a with
        | none => emitReg prog (.const 0)
        | some arc => step.emitArcWidth _ _ arc _ _ prog).2.length
    cases decodeArc _ _ _ a with
    | none => exact emitReg_lt ..
    | some arc => exact step.emitArcWidth_lt ..
  | _ :: _, _, _, _, .cons _ rest, _, _, s + 1, a, _, _, _ =>
    emitShrinkHistoryWidth_lt rest ..

theorem emitShrinkHistoryWidth_length_le {port suffix : ℕ} :
    ∀ {js : List ℕ} {n : ℕ}
      {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      (hist : ShrinkVertexHistory port suffix js A C) (res power s a : ℕ)
      (wReg : ℕ → ℕ → ℕ) (rowReg : Fin (guessRows port suffix js n) → Fin 8 → ℕ)
      (prog : List CompactReg),
      (emitShrinkHistoryWidth hist res power s a wReg rowReg prog).2.length ≤ prog.length + 5
  | _, _, _, _, .nil _, _, _, _, _, _, _, _ => by simp [emitShrinkHistoryWidth, emitReg]
  | _ :: _, _, _, _, .cons step _, _, _, 0, a, _, _, prog => by
    change (match decodeArc _ _ _ a with
      | none => emitReg prog (.const 0)
      | some arc => step.emitArcWidth _ _ arc _ _ prog).2.length ≤ prog.length + 5
    cases decodeArc _ _ _ a with
    | none => simp [emitReg]
    | some arc => exact step.emitArcWidth_length_le ..
  | _ :: _, _, _, _, .cons _ rest, _, _, s + 1, a, _, _, _ =>
    emitShrinkHistoryWidth_length_le rest ..

theorem emitShrinkHistoryWidth_sound {S : ShrinkGrid K} {port suffix : ℕ} :
    ∀ {js : List ℕ} {n : ℕ}
      {A : Level n (2 ^ js.headD port) (laneBits port suffix js)}
      {C : Level (beforeRefresh js n) (2 ^ port) (port + suffix)}
      {hist : ShrinkVertexHistory port suffix js A C}
      {N : A.Network K} {M : C.Network K}
      {words : PayloadTape (guessRows port suffix js n)}
      (sel : SelectedShrinks S port suffix hist N M words)
      (s a : ℕ) (wReg : ℕ → ℕ → ℕ)
      (rowReg : Fin (guessRows port suffix js n) → Fin 8 → ℕ)
      {bound Wmax WordMax : ℕ} {input : List Bool} {prog : List CompactReg}
      (_ : ∀ p ∈ hist.depsAt (s + 1) a,
        match p with
        | .inl (s', a') =>
          wReg s' a' < prog.length ∧
          (runCompactRegs bound input prog).getD (wReg s' a') 0 = sel.widthAt s' a' ∧
          sel.widthAt s' a' ≤ Wmax
        | .inr (i, c) =>
          rowReg i c < prog.length ∧
          (runCompactRegs bound input prog).getD (rowReg i c) 0 = words i c ∧
          words i c ≤ WordMax)
      (_ : (maxStageDeg port js + 1) * Wmax * (S.power + 1) + (S.power + 1) + WordMax ≤ bound),
      let r := emitShrinkHistoryWidth hist S.resolution S.power s a wReg rowReg prog
      (runCompactRegs bound input r.2).getD r.1 0 = sel.widthAt (s + 1) a
  | [], _, _, _, _, _, _, _, .nil .., s, a, _, _, bound, _, _, _, _, _, _ => by
    change (runCompactRegs bound _ (_ ++ [.const 0])).getD _ 0 = _
    simp only [SelectedShrinks.widthAt, Nat.succ_ne_zero, ite_false]
    exact getD_runCompactRegs_append_last rfl (Nat.zero_le bound)
  | j :: js, n, A, C, _, N, M, words,
      .cons (step := step) (rest := rest) term order layout grid stored later, 0, a, wReg, rowReg,
      bound, Wmax, WordMax, input, prog, hdeps, hbd => by
    change (let r :=
              match decodeArc (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port)
                  (laneBits port suffix js) a with
              | none => emitReg prog (.const 0)
              | some arc => step.emitArcWidth S.resolution S.power arc
                  (fun a' => wReg 0 (ShrinkVertexStep.arcNumber _ _ _ a'))
                  (fun m sup => rowReg (Fin.castAdd (guessRows port suffix js _)
                    (step.motifAt.symm m)) (NativeAdmission.supplyOrder.symm sup)) prog
            (runCompactRegs bound input r.2).getD r.1 0) = later.widthAt 0 a
    rw [later.widthAt_zero]
    change _ =
      (Option.map (step.outputNumbering.network term.network).width
        (decodeArc (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port)
          (laneBits port suffix js) a)).getD 0
    cases harc : decodeArc (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port)
        (laneBits port suffix js) a with
    | none =>
      dsimp only [Option.map_none, Option.getD_none]
      change (runCompactRegs bound input (prog ++ [.const 0])).getD prog.length 0 = 0
      exact getD_runCompactRegs_append_last rfl (Nat.zero_le bound)
    | some arc =>
      dsimp only [Option.map_some, Option.getD_some]
      have hdeg : quarter (2 ^ j) ≤ maxStageDeg port (j :: js) :=
        quarter_head_le_maxStageDeg port j js
      have hbd' : (quarter (2 ^ j) * Wmax + Wmax + 1) * (S.power + 1) + WordMax ≤ bound := by
        have h1 : quarter (2 ^ j) * Wmax + Wmax ≤ (maxStageDeg port (j :: js) + 1) * Wmax := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right Wmax hdeg) Wmax
        have h2 : (quarter (2 ^ j) * Wmax + Wmax) * (S.power + 1) ≤
            (maxStageDeg port (j :: js) + 1) * Wmax * (S.power + 1) :=
          Nat.mul_le_mul_right (S.power + 1) h1
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have harc' : decodeArc (n * 2 ^ tagBits (2 ^ (j :: js).headD port)) (2 ^ js.headD port)
            (laneBits port suffix js) a = some arc := harc
      refine step.emitArcWidth_sound S N term order grid arc _ _ ?_ ?_ hbd'
      · intro a' ha'
        have hmem : Sum.inl (0, (ShrinkVertexStep.arcNumber _ _ _ a' : ℕ)) ∈
            (ShrinkVertexHistory.cons step rest).depsAt 1 a := by
          change _ ∈ ShrinkVertexHistory.stepDeps step a
          unfold ShrinkVertexHistory.stepDeps
          rw [harc']
          exact List.mem_append_left _
            (List.mem_map_of_mem (arcNumber_mem_arcNums (S := {b' | step.DemandOf arc b'}) ha'))
        have h := hdeps _ hmem
        change _ ∧ _ = widthNum N _ ∧ widthNum N _ ≤ Wmax at h
        have hwN : widthNum N (ShrinkVertexStep.arcNumber _ _ _ a') = N.width a' :=
          widthNum_arcNumber N a'
        rw [hwN] at h
        exact h
      · intro sup m idx hs
        classical
        have hmem : Sum.inr (Fin.castAdd (guessRows port suffix js _) (step.motifAt.symm m),
              NativeAdmission.supplyOrder.symm sup) ∈
            (ShrinkVertexHistory.cons step rest).depsAt 1 a := by
          change _ ∈ ShrinkVertexHistory.stepDeps step a
          unfold ShrinkVertexHistory.stepDeps
          rw [harc']
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨step.motifAt.symm m, ?_,
            List.mem_map.mpr ⟨NativeAdmission.supplyOrder.symm sup, List.mem_finRange _, rfl⟩⟩)
          refine Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, sup, idx, ?_⟩)
          rwa [Equiv.apply_symm_apply]
        have h := hdeps _ hmem
        have hst := stored (step.motifAt.symm m) sup
        rw [Equiv.apply_symm_apply] at hst
        simpa [hst] using h
  | j :: js, n, A, C, _, N, M, words,
      .cons (step := step) (rest := rest) term order layout grid stored later, s + 1, a, wReg,
      rowReg, bound, Wmax, WordMax, input, prog, hdeps, hbd => by
    exact emitShrinkHistoryWidth_sound later s a
      (fun s' a' => wReg (s' + 1) a')
      (fun i c => rowReg (Fin.natAdd (ShrinkVertexStep.bundleCount n j (laneBits port suffix js) *
        (3 * quarter (2 ^ j))) i) c)
      (fun p hp => by
        have hmem : p.lift ∈ (ShrinkVertexHistory.cons step rest).depsAt (s + 2) a :=
          List.mem_map_of_mem hp
        have h := hdeps _ hmem
        rcases p with ⟨s', a'⟩ | ⟨i, c⟩ <;> exact h)
      (by
        have htail := maxStageDeg_tail_le port j js
        have h1 : (maxStageDeg port js + 1) * Wmax * (S.power + 1) ≤
            (maxStageDeg port (j :: js) + 1) * Wmax * (S.power + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right htail 1))
        omega)

/-- Emit a non-input stage width `(b, s)` (with `b > 0 ∨ s > 0`) for `history` given `qMap`. -/
noncomputable def VertexIteration.emitPosWidth :
    {k n : ℕ} → {L : Level n T.degree (T.inputLanes r k)} →
    {F : Level (T.outputBases k n) T.degree r} →
    (history : VertexIteration T r k L F) →
    (b s a : ℕ) → (qMap : T.HaloQuantity r k n → ℕ) →
    List CompactReg → ℕ × List CompactReg
  | 0, _, _, _, .nil _, _, _, _, _, prog => emitReg prog (.const 0)
  | _ + 1, _, _, _, .cons _ _, 0, 0, _, _, prog => emitReg prog (.const 0)
  | k + 1, n, _, _, .cons block _, 0, s + 1, a, qMap, prog =>
    emitShrinkHistoryWidth block.shrinking T.grid.resolution T.grid.power s a
      (fun s' a' => qMap (.width 0 s' a'))
      (fun i c => qMap (.word (.inl (shrinkWord v (T.inputLanes r k) n i c))))
      prog
  | k + 1, n, _, _, .cons block rest, b + 1, s, a, qMap, prog =>
    if b = 0 ∧ s = 0 then
      match decodeArc (T.nextBases n) T.degree (T.inputLanes r k) a with
      | none => emitReg prog (.const 0)
      | some arc =>
        RefreshNumbering.emitRestoredArcWidth block.middle T.graph v.portOrder v.loopless T.slots
          T.resolution T.power arc
          (fun a' => qMap (.width 0 T.degrees.length (ShrinkVertexStep.arcNumber _ _ _ a')))
          (fun y portIdx dir =>
            qMap (.word (.inl (refreshWord e (T.inputLanes r k) n y portIdx dir))))
          prog
    else
      emitPosWidth rest b s a (fun q' => qMap q'.lift) prog

theorem VertexIteration.emitPosWidth_prefix :
    ∀ {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
      {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F)
      (b s a : ℕ) (qMap : T.HaloQuantity r k n → ℕ) (prog : List CompactReg),
      prog <+: (history.emitPosWidth v e b s a qMap prog).2
  | 0, _, _, _, .nil _, _, _, _, _, _ => emitReg_prefix ..
  | _ + 1, _, _, _, .cons _ _, 0, 0, _, _, _ => emitReg_prefix ..
  | _ + 1, _, _, _, .cons block _, 0, s + 1, a, _, _ =>
    emitShrinkHistoryWidth_prefix block.shrinking ..
  | _ + 1, _, _, _, .cons block rest, b + 1, s, a, qMap, prog => by
    change prog <+: (if b = 0 ∧ s = 0 then _ else emitPosWidth v e rest b s a _ prog).2
    split_ifs
    · cases decodeArc _ _ _ a with
      | none => exact emitReg_prefix ..
      | some arc => exact RefreshNumbering.emitRestoredArcWidth_prefix ..
    · exact emitPosWidth_prefix rest ..

theorem VertexIteration.emitPosWidth_lt :
    ∀ {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
      {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F)
      (b s a : ℕ) (qMap : T.HaloQuantity r k n → ℕ) (prog : List CompactReg),
      (history.emitPosWidth v e b s a qMap prog).1 <
        (history.emitPosWidth v e b s a qMap prog).2.length
  | 0, _, _, _, .nil _, _, _, _, _, _ => emitReg_lt ..
  | _ + 1, _, _, _, .cons _ _, 0, 0, _, _, _ => emitReg_lt ..
  | _ + 1, _, _, _, .cons block _, 0, s + 1, a, _, _ =>
    emitShrinkHistoryWidth_lt block.shrinking ..
  | _ + 1, _, _, _, .cons block rest, b + 1, s, a, qMap, prog => by
    change (if b = 0 ∧ s = 0 then _ else emitPosWidth v e rest b s a _ prog).1 <
      (if b = 0 ∧ s = 0 then _ else emitPosWidth v e rest b s a _ prog).2.length
    split_ifs
    · cases decodeArc _ _ _ a with
      | none => exact emitReg_lt ..
      | some arc => exact RefreshNumbering.emitRestoredArcWidth_lt ..
    · exact emitPosWidth_lt rest ..

theorem VertexIteration.emitPosWidth_length_le :
    ∀ {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
      {F : Level (T.outputBases k n) T.degree r} (history : VertexIteration T r k L F)
      (b s a : ℕ) (qMap : T.HaloQuantity r k n → ℕ) (prog : List CompactReg),
      (history.emitPosWidth v e b s a qMap prog).2.length ≤ prog.length + 5
  | 0, _, _, _, .nil _, _, _, _, _, _ => by simp [emitPosWidth, emitReg]
  | _ + 1, _, _, _, .cons _ _, 0, 0, _, _, prog => by
    change (emitReg prog (.const 0)).2.length ≤ prog.length + 5
    simp [emitReg]
  | _ + 1, _, _, _, .cons block _, 0, s + 1, a, _, _ =>
    emitShrinkHistoryWidth_length_le block.shrinking ..
  | _ + 1, _, _, _, .cons block rest, b + 1, s, a, qMap, prog => by
    change (if b = 0 ∧ s = 0 then _ else emitPosWidth v e rest b s a _ prog).2.length ≤
      prog.length + 5
    split_ifs
    · cases decodeArc _ _ _ a with
      | none => simp [emitReg]
      | some arc => exact (RefreshNumbering.emitRestoredArcWidth_length_le ..).trans (by omega)
    · exact emitPosWidth_length_le rest ..

theorem VertexIteration.emitPosWidth_sound :
    ∀ {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
      {F : Level (T.outputBases k n) T.degree r} {history : VertexIteration T r k L F}
      {N : L.Network K} {M : F.Network K} {tape : T.IterationTape r k n}
      (sel : SelectedBlocks v r history N M tape) (b s a : ℕ)
      (_ : ¬ (b = 0 ∧ s = 0))
      (qMap : T.HaloQuantity r k n → ℕ)
      {bound Wmax WordMax : ℕ} {input : List Bool} {prog : List CompactReg}
      (_ : ∀ p ∈ history.deps v e (.width b s a),
        qMap p < prog.length ∧
        (runCompactRegs bound input prog).getD (qMap p) 0 = sel.value e p ∧
        sel.value e p ≤ max Wmax WordMax)
      (_ : ∀ b' s' a', sel.widthAt b' s' a' ≤ Wmax)
      (_ : ∀ w, tapeWord v e tape w ≤ WordMax)
      (_ : qtyValFactor T * (Wmax + WordMax + 1) ≤ bound),
      let res := history.emitPosWidth v e b s a qMap prog
      (runCompactRegs bound input res.2).getD res.1 0 = sel.widthAt b s a
  | 0, _, _, _, _, _, _, _, .nil .., b, s, a, hne, _, bound, _, _, _, _, _, _, _, _ => by
    change (runCompactRegs bound _ (_ ++ [.const 0])).getD _ 0 = _
    simp only [SelectedBlocks.widthAt, ite_eq_right hne]
    exact getD_runCompactRegs_append_last rfl (Nat.zero_le bound)
  | _ + 1, _, _, _, _, _, _, _, .cons .., 0, 0, _, hne, _, _, _, _, _, _, _, _, _, _ =>
    absurd ⟨rfl, rfl⟩ hne
  | k + 1, n, L, F, _, N, M, tape, .cons (block := block) (rest := rest) choice words shrinking
      later, 0, s + 1, a, _, qMap, bound, Wmax, WordMax, input, prog, hdeps, hwMax, hwordMax,
      hbd => by
    have hbd1 : (maxStageDeg T.port T.degrees + 1) * Wmax * (T.grid.power + 1) +
        (T.grid.power + 1) + WordMax ≤ bound := by
      -- The coefficients in the expanded budget dominate each required term.
      refine le_trans ?_ hbd
      unfold qtyValFactor
      ring_nf
      omega
    refine emitShrinkHistoryWidth_sound shrinking s a _ _ (fun p hp => ?_) hbd1
    have hmem : shrinkQuantity v p ∈
        (VertexIteration.cons block rest).deps v e (.width 0 (s + 1) a) :=
      List.mem_map_of_mem hp
    have hd := hdeps _ hmem
    rcases p with ⟨s', a'⟩ | ⟨i, c⟩
    · exact ⟨hd.1, hd.2.1, hwMax 0 s' a'⟩
    · have hval : (SelectedBlocks.cons (tape := tape) choice words shrinking later).value e
          (.word (.inl (shrinkWord v (T.inputLanes r k) n i c))) = choice.tape i c := by
        change visitOrder v e (T.inputLanes r k) n tape.1 (shrinkWord v _ n i c) = _
        rw [visitOrder_shrinkWord, ← words]
        rfl
      refine ⟨hd.1, hd.2.1.trans hval, ?_⟩
      rw [← hval]
      exact hwordMax _
  | k + 1, n, L, F, _, N, M, tape, .cons (block := block) (rest := rest) choice words shrinking
      later, b + 1, s, a, _, qMap, bound, Wmax, WordMax, input, prog, hdeps, hwMax, hwordMax,
      hbd => by
    by_cases hbs : b = 0 ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := hbs
      change (let result :=
                match decodeArc (T.nextBases n) T.degree (T.inputLanes r k) a with
                | none => emitReg prog (.const 0)
                | some arc => RefreshNumbering.emitRestoredArcWidth block.middle T.graph
                    v.portOrder v.loopless T.slots T.resolution T.power arc
                    (fun a' => qMap (.width 0 T.degrees.length
                      (ShrinkVertexStep.arcNumber _ _ _ a')))
                    (fun y portIdx dir =>
                      qMap (.word (.inl (refreshWord e (T.inputLanes r k) n y portIdx dir)))) prog
              (runCompactRegs bound input result.2).getD result.1 0) = later.widthAt 0 0 a
      rw [later.widthAt_zero_zero]
      unfold widthNum
      cases harc : decodeArc (T.nextBases n) T.degree (T.inputLanes r k) a with
      | none =>
        change (runCompactRegs bound input (prog ++ [.const 0])).getD prog.length 0 = 0
        exact getD_runCompactRegs_append_last rfl (Nat.zero_le bound)
      | some arc =>
        simp only [Option.map_some, Option.getD_some]
        have hout : _ = (RefreshNumbering.termNetwork block.middle choice.middle
            v.portOrder v.loopless T.slots choice.term).width arc :=
          Level.Network.width_eq_of_heq block.restored.symm choice.output arc
        rw [hout]
        have hbd1 : (2 ^ T.port + 1) * Wmax + (Wmax + 1) * (T.power + 1) + WordMax ≤ bound := by
          refine le_trans ?_ hbd
          unfold qtyValFactor
          ring_nf
          omega
        refine RefreshNumbering.emitRestoredArcWidth_sound block.middle choice.middle T.graph
          v.portOrder v.loopless T.slots choice.term choice.indexed arc _ _ ?_ ?_ hbd1
        · intro a' ha'
          have hmem : HaloQuantity.width 0 T.degrees.length
              (ShrinkVertexStep.arcNumber _ _ _ a') ∈
              (VertexIteration.cons block rest).deps v e (.width 1 0 a) := by
            simp only [VertexIteration.deps, ite_true, and_self, refreshDeps, harc]
            exact List.mem_append_left _ (List.mem_map_of_mem (arcNumber_mem_arcNums ha'))
          have hd := hdeps _ hmem
          have hval : (SelectedBlocks.cons (tape := tape) choice words shrinking later).value e
              (.width 0 T.degrees.length (ShrinkVertexStep.arcNumber _ _ _ a')) =
              choice.middle.width a' := by
            change shrinking.widthAt T.degrees.length (ShrinkVertexStep.arcNumber _ _ _ a') = _
            rw [shrinking.widthAt_length, widthNum_arcNumber]
          refine ⟨hd.1, hd.2.1.trans hval, ?_⟩
          rw [← hval]
          exact hwMax 0 T.degrees.length _
        · intro portIdx dir
          set y := ((RefreshNumbering.output block.middle T.graph v.portOrder v.loopless
            T.slots).edges.symm arc).1.1
          have hmem :
              (HaloQuantity.word (Sum.inl (refreshWord e (T.inputLanes r k) n y portIdx dir)) :
                T.HaloQuantity r (k + 1) n) ∈
              (VertexIteration.cons block rest).deps v e (.width 1 0 a) := by
            simp only [VertexIteration.deps, ite_true, and_self, refreshDeps, harc]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨_,
              List.mem_map.mpr ⟨(portIdx, dir), Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩,
              rfl⟩)
          have hd := hdeps _ hmem
          have hval : (SelectedBlocks.cons (tape := tape) choice words shrinking later).value e
              (.word (.inl (refreshWord e (T.inputLanes r k) n y portIdx dir))) =
              ((choice.indexed.indices y).val (portIdx, dir)).val := by
            change visitOrder v e (T.inputLanes r k) n tape.1 (refreshWord e _ n y portIdx dir) = _
            rw [visitOrder_refreshWord, ← words]
            rfl
          refine ⟨hd.1, hd.2.1.trans hval, ?_⟩
          rw [← hval]
          exact hwordMax _
    · have hstep_eq : (VertexIteration.cons block rest).emitPosWidth v e (b + 1) s a qMap prog =
          rest.emitPosWidth v e b s a (fun q' => qMap q'.lift) prog := by
        change (if b = 0 ∧ s = 0 then _ else _) = _
        rw [ite_eq_right hbs]
      change (runCompactRegs bound input _).getD _ 0 = later.widthAt b s a
      rw [hstep_eq]
      refine emitPosWidth_sound later b s a hbs (fun q' => qMap q'.lift) (fun p hp => ?_)
        (fun b' s' a' => hwMax (b' + 1) s' a') (fun w => hwordMax (.inr w)) hbd
      have hmem : p.lift ∈ (VertexIteration.cons block rest).deps v e (.width (b + 1) s a) := by
        simp only [VertexIteration.deps, ite_eq_right hbs]
        exact List.mem_map_of_mem hp
      have hd := hdeps _ hmem
      have hv := SelectedBlocks.value_lift e choice words shrinking later p
      rw [hv] at hd
      exact hd

/-- Emit a single halo quantity `q` for `history` given `qMap`. -/
noncomputable def VertexIteration.emitQuantity {k n : ℕ}
    {L : Level n T.degree (T.inputLanes r k)} {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L F) (N : L.Network K) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) (q : T.HaloQuantity r k n)
    (qMap : T.HaloQuantity r k n → ℕ) (prog : List CompactReg) : ℕ × List CompactReg :=
  match q with
  | .word w => emitReg prog (.word (wordPos v e L Wd x w))
  | .width 0 0 a => emitReg prog (.const (widthNum N a))
  | .width b s a => history.emitPosWidth v e b s a qMap prog

theorem VertexIteration.emitQuantity_prefix {k n : ℕ}
    {L : Level n T.degree (T.inputLanes r k)} {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L F) (N : L.Network K) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) (q : T.HaloQuantity r k n)
    (qMap : T.HaloQuantity r k n → ℕ) (prog : List CompactReg) :
    prog <+: (history.emitQuantity v e N Wd x q qMap prog).2 := by
  cases q with
  | word _ => exact emitReg_prefix ..
  | width b s a =>
    cases b with
    | zero =>
      cases s with
      | zero => exact emitReg_prefix ..
      | succ s => exact history.emitPosWidth_prefix v e 0 (s + 1) a qMap prog
    | succ b => exact history.emitPosWidth_prefix v e (b + 1) s a qMap prog

theorem VertexIteration.emitQuantity_lt {k n : ℕ}
    {L : Level n T.degree (T.inputLanes r k)} {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L F) (N : L.Network K) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) (q : T.HaloQuantity r k n)
    (qMap : T.HaloQuantity r k n → ℕ) (prog : List CompactReg) :
    (history.emitQuantity v e N Wd x q qMap prog).1 <
      (history.emitQuantity v e N Wd x q qMap prog).2.length := by
  cases q with
  | word _ => exact emitReg_lt ..
  | width b s a =>
    cases b with
    | zero =>
      cases s with
      | zero => exact emitReg_lt ..
      | succ s => exact history.emitPosWidth_lt v e 0 (s + 1) a qMap prog
    | succ b => exact history.emitPosWidth_lt v e (b + 1) s a qMap prog

theorem VertexIteration.emitQuantity_length_le {k n : ℕ}
    {L : Level n T.degree (T.inputLanes r k)} {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L F) (N : L.Network K) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) (q : T.HaloQuantity r k n)
    (qMap : T.HaloQuantity r k n → ℕ) (prog : List CompactReg) :
    (history.emitQuantity v e N Wd x q qMap prog).2.length ≤ prog.length + 5 := by
  cases q with
  | word _ => simp [emitQuantity, emitReg]
  | width b s a =>
    cases b with
    | zero =>
      cases s with
      | zero => simp [emitQuantity, emitReg]
      | succ s => exact history.emitPosWidth_length_le v e 0 (s + 1) a qMap prog
    | succ b => exact history.emitPosWidth_length_le v e (b + 1) s a qMap prog

open Classical in
/-- Fold `emitQuantity` over a list of halo quantities, updating `qMap`. -/
noncomputable def VertexIteration.compileQuantityList {k n : ℕ}
    {L : Level n T.degree (T.inputLanes r k)} {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L F) (N : L.Network K) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) :
    List (T.HaloQuantity r k n) → List CompactReg → (T.HaloQuantity r k n → ℕ) →
      List CompactReg × (T.HaloQuantity r k n → ℕ)
  | [], prog, qMap => (prog, qMap)
  | q :: qs, prog, qMap =>
    let (rq, prog1) := history.emitQuantity v e N Wd x q qMap prog
    let qMap1 := fun p => if p = q then rq else qMap p
    history.compileQuantityList N Wd x qs prog1 qMap1

/-- Compile all listed halo quantities `history.quantities v e ∅ {x}` starting from `[.const 0]`
(register `0` is always the constant `0`). -/
noncomputable def VertexIteration.compileQuantities {k n : ℕ}
    {L : Level n T.degree (T.inputLanes r k)} {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L F) (N : L.Network K) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) :
    List CompactReg × (T.HaloQuantity r k n → ℕ) :=
  history.compileQuantityList v e N Wd x (history.quantities v e ∅ {x}) [.const 0] (fun _ => 0)

theorem VertexIteration.compileQuantityList_prefix {k n : ℕ}
    {L : Level n T.degree (T.inputLanes r k)} {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L F) (N : L.Network K) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) (qs : List (T.HaloQuantity r k n))
    (prog : List CompactReg) (qMap : T.HaloQuantity r k n → ℕ) :
    prog <+: (history.compileQuantityList v e N Wd x qs prog qMap).1 := by
  induction qs generalizing prog qMap with
  | nil => exact List.prefix_refl prog
  | cons q qs ih =>
    exact (history.emitQuantity_prefix v e N Wd x q qMap prog).trans (ih _ _)

theorem VertexIteration.compileQuantityList_length_le {k n : ℕ}
    {L : Level n T.degree (T.inputLanes r k)} {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L F) (N : L.Network K) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) (qs : List (T.HaloQuantity r k n))
    (prog : List CompactReg) (qMap : T.HaloQuantity r k n → ℕ) :
    (history.compileQuantityList v e N Wd x qs prog qMap).1.length ≤
      prog.length + 5 * qs.length := by
  induction qs generalizing prog qMap with
  | nil => simp [compileQuantityList]
  | cons q qs ih =>
    have h1 := history.emitQuantity_length_le v e N Wd x q qMap prog
    have h2 := ih (history.emitQuantity v e N Wd x q qMap prog).2
      (fun p => @ite _ (p = q) (Classical.propDecidable _)
        (history.emitQuantity v e N Wd x q qMap prog).1 (qMap p))
    simp only [compileQuantityList, List.length_cons] at h2 ⊢
    omega

theorem VertexIteration.length_compileQuantities_le {k n : ℕ}
    {L : Level n T.degree (T.inputLanes r k)} {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L F) (N : L.Network K) (Wd : ℕ)
    (x : Fin (T.outputBases k n) × BitString r) :
    (history.compileQuantities v e N Wd x).1.length ≤
      1 + 5 * (history.quantities v e ∅ {x}).length :=
  history.compileQuantityList_length_le v e N Wd x (history.quantities v e ∅ {x}) [.const 0] _

/-- **Main soundness theorem for `compileQuantities`**: on the union-halo slice of a guess tape
`t` whose decoded tape is `tape`, when `qtyCeiling T k W Wd ≤ bound`, every quantity
`q ∈ history.quantities v e ∅ {x}` is held in `(compileQuantities ...).2 q` with exact value
`sel.value e q` (and register `0` holds `0`). -/
theorem VertexIteration.runCompactRegs_compileQuantities {k n W Wd : ℕ}
    {L : Level n T.degree (T.inputLanes r k)} {F : Level (T.outputBases k n) T.degree r}
    {history : VertexIteration T r k L F} {N : L.Network K} {M : F.Network K}
    {tape : T.IterationTape r k n} (sel : SelectedBlocks v r history N M tape)
    (hW : ∀ a, N.width a ≤ W) (hfits : TapeFits v e r k n Wd tape)
    (t : BitString (guessBitCharge T r k n Wd))
    (ht : tape = ((iterationBits v e r k n Wd).symm t).val)
    (x : Fin (T.outputBases k n) × BitString r)
    {bound : ℕ} (hbound : qtyCeiling T k W Wd ≤ bound) :
    let res := history.compileQuantities v e N Wd x
    let regs := runCompactRegs bound (List.ofFn (t ∘ unionEmbedding v e L Wd x)) res.1
    0 < res.1.length ∧ regs.getD 0 0 = 0 ∧
    ∀ q ∈ history.quantities v e ∅ {x},
      res.2 q < res.1.length ∧ regs.getD (res.2 q) 0 = sel.value e q := by
  classical
  let halo := List.ofFn (t ∘ unionEmbedding v e L Wd x)
  let Wmax := T.fieldGrowth ^ k * (W + 1)
  let WordMax := 2 ^ (stageBits T Wd + k * growthBits T)
  have hwMax : ∀ b s a, sel.widthAt b s a ≤ Wmax := sel.widthAt_le hW
  have hwordMax : ∀ w, tapeWord v e tape w ≤ WordMax := fun w =>
    (tapeWord_lt_of_tapeFits hfits w).le
  have hmax : max Wmax WordMax ≤ bound := (max_le_qtyCeiling T k W Wd).trans hbound
  have hbd : qtyValFactor T * (Wmax + WordMax + 1) ≤ bound := hbound
  have hvalLe : ∀ q : T.HaloQuantity r k n, sel.value e q ≤ max Wmax WordMax := fun q => by
    cases q with
    | word w => exact (hwordMax w).trans (le_max_right ..)
    | width b s a => exact (hwMax b s a).trans (le_max_left ..)
  have hstep : ∀ (qs suf : List (T.HaloQuantity r k n))
      (prog : List CompactReg) (qMap : T.HaloQuantity r k n → ℕ),
      (∀ q ∈ suf, q ∈ history.quantities v e ∅ {x}) →
      (∀ q ∈ suf, ∀ p ∈ history.deps v e q, p ∈ qs ∨ (p ∈ suf ∧ p.rank < q.rank)) →
      suf.Pairwise (fun p q => p.rank ≤ q.rank) →
      (∀ p ∈ qs, qMap p < prog.length ∧
        (runCompactRegs bound halo prog).getD (qMap p) 0 = sel.value e p) →
      let res := history.compileQuantityList v e N Wd x suf prog qMap
      ∀ p ∈ qs ++ suf, res.2 p < res.1.length ∧
        (runCompactRegs bound halo res.1).getD (res.2 p) 0 = sel.value e p := by
    intro qs suf
    induction suf generalizing qs with
    | nil =>
      intro prog qMap _ _ _ hinv
      dsimp only [compileQuantityList]
      intro p hp
      rw [List.append_nil] at hp
      exact hinv p hp
    | cons q suf ih =>
      intro prog qMap hsuf hdep hpw hinv
      have hq_mem : q ∈ history.quantities v e ∅ {x} := hsuf q List.mem_cons_self
      have hq_deps : ∀ p ∈ history.deps v e q, p ∈ qs := by
        intro p hp
        rcases hdep q List.mem_cons_self p hp with h1 | ⟨h2, hlt⟩
        · exact h1
        · rcases List.mem_cons.mp h2 with rfl | hmem
          · exact absurd hlt (lt_irrefl _)
          · have hle := (List.pairwise_cons.mp hpw).1 p hmem
            omega
      have hq_val :
          let r := history.emitQuantity v e N Wd x q qMap prog
          r.1 < r.2.length ∧
          (runCompactRegs bound halo r.2).getD r.1 0 = sel.value e q := by
        refine ⟨history.emitQuantity_lt v e N Wd x q qMap prog, ?_⟩
        cases q with
        | word w =>
          have hw' : w ∈ history.haloWords v e ∅ {x} := by
            rcases (history.mem_quantities v e ∅ {x} _).mp hq_mem with h | h
            · obtain ⟨w', hw', he⟩ := List.mem_map.mp h
              cases he
              exact (history.mem_wordList v e ∅ {x} _).mp hw'
            · exact absurd (history.rank_pos_of_mem_widthList h) (lt_irrefl 0)
          have heval : (CompactReg.word (wordPos v e L Wd x w)).evalRaw halo
              (runCompactRegs bound halo prog) = sel.value e (.word w) := by
            change (Recipe.Reg.word (wordPos v e L Wd x w)).eval halo
              (runCompactRegs bound halo prog) = tapeWord v e tape w
            rw [history.eval_wordPos_of_mem v e hw' t, ← ht]
          exact getD_runCompactRegs_append_last heval ((hvalLe (.word w)).trans hmax)
        | width b s a =>
          by_cases hbs : b = 0 ∧ s = 0
          · obtain ⟨rfl, rfl⟩ := hbs
            have heval : (CompactReg.const (widthNum N a)).evalRaw halo
                (runCompactRegs bound halo prog) = sel.value e (.width 0 0 a) := by
              simp only [CompactReg.evalRaw, SelectedBlocks.value_width,
                SelectedBlocks.widthAt_zero_zero]
            exact getD_runCompactRegs_append_last heval ((hvalLe (.width 0 0 a)).trans hmax)
          · have hemit : history.emitQuantity v e N Wd x (.width b s a) qMap prog =
                history.emitPosWidth v e b s a qMap prog := by
              cases b with
              | zero =>
                cases s with
                | zero => exact absurd ⟨rfl, rfl⟩ hbs
                | succ s => rfl
              | succ b => rfl
            rw [hemit]
            refine history.emitPosWidth_sound v e sel b s a hbs qMap (fun p hp => ?_)
              hwMax hwordMax hbd
            have h1 := hinv p (hq_deps p hp)
            exact ⟨h1.1, h1.2, hvalLe p⟩
      let rq := (history.emitQuantity v e N Wd x q qMap prog).1
      let prog1 := (history.emitQuantity v e N Wd x q qMap prog).2
      let qMap1 := fun p => @ite _ (p = q) (Classical.propDecidable _) rq (qMap p)
      have hpref : prog <+: prog1 := history.emitQuantity_prefix v e N Wd x q qMap prog
      have hinv1 : ∀ p ∈ qs ++ [q], qMap1 p < prog1.length ∧
          (runCompactRegs bound halo prog1).getD (qMap1 p) 0 = sel.value e p := by
        intro p hp
        by_cases hpq : p = q
        · subst hpq
          simpa [qMap1] using hq_val
        · have hp' : p ∈ qs := by
            rcases List.mem_append.mp hp with h | h
            · exact h
            · simp only [List.mem_singleton] at h; exact absurd h hpq
          have h1 := hinv p hp'
          simp only [qMap1, ite_eq_right hpq]
          exact ⟨h1.1.trans_le hpref.length_le,
            (getD_runCompactRegs_of_prefix hpref h1.1).trans h1.2⟩
      have hres := ih (qs ++ [q]) prog1 qMap1
        (fun q' hq' => hsuf q' (List.mem_cons_of_mem q hq'))
        (fun q' hq' p hp => by
          rcases hdep q' (List.mem_cons_of_mem q hq') p hp with h1 | ⟨h2, hlt⟩
          · exact Or.inl (List.mem_append_left _ h1)
          · rcases List.mem_cons.mp h2 with rfl | hmem
            · exact Or.inl (List.mem_append_right _ List.mem_cons_self)
            · exact Or.inr ⟨hmem, hlt⟩)
        (List.pairwise_cons.mp hpw).2 hinv1
      dsimp only [VertexIteration.compileQuantityList]
      intro p hp
      have hp' : p ∈ (qs ++ [q]) ++ suf := by simpa [List.append_assoc] using hp
      exact hres p hp'
  have hbase : ∀ p ∈ ([] : List (T.HaloQuantity r k n)),
      (0 : ℕ) < ([CompactReg.const 0] : List CompactReg).length ∧
      (runCompactRegs bound halo [.const 0]).getD 0 0 = sel.value e p := by
    intro p hp; simp at hp
  have hall := hstep [] (history.quantities v e ∅ {x}) [.const 0] (fun _ => 0)
    (fun q hq => hq)
    (fun q hq p hp => by
      rcases q with w | ⟨b, s, a⟩
      · simp [VertexIteration.deps_word] at hp
      · exact Or.inr (history.deps_mem_quantities v e ∅ {x} hq p hp))
    (history.pairwise_quantities v e ∅ {x}) hbase
  have hpref0 : [CompactReg.const 0] <+: (history.compileQuantities v e N Wd x).1 :=
    history.compileQuantityList_prefix v e N Wd x _ _ _
  have h0len : 0 < (history.compileQuantities v e N Wd x).1.length :=
    lt_of_lt_of_le (by simp) hpref0.length_le
  have h0val :
      (runCompactRegs bound halo (history.compileQuantities v e N Wd x).1).getD 0 0 = 0 := by
    rw [getD_runCompactRegs_of_prefix hpref0 (by simp)]
    simp [runCompactRegs, CompactReg.evalRaw]
  exact ⟨h0len, h0val, fun q hq => hall q (by simpa using hq)⟩

/-! ### Appending the `T.degree` terminal departure widths -/

/-- Compute the register index of departure arc `d : Fin T.degree` of terminal position `x`,
appending at most 2 registers per departure arc. -/
noncomputable def VertexIteration.emitDepartureArc :
    {k n : ℕ} → {L : Level n T.degree (T.inputLanes r k)} →
    {F : Level (T.outputBases k n) T.degree r} →
    (history : VertexIteration T r k L F) → (N : L.Network K) →
    (x : Fin (T.outputBases k n) × BitString r) →
    (qMap : T.HaloQuantity r k n → ℕ) → (d : Fin T.degree) → (prog : List CompactReg) →
    ℕ × List CompactReg
  | 0, _, _, _, .nil _, N, x, _, d, prog =>
    emitReg prog (.const (N.width ((x.1, d), x.2)))
  | k + 1, _, _, _, .cons block rest, _, x, qMap, d, prog =>
    (VertexIteration.cons block rest).emitPosWidth v e (k + 1) 0
      (ShrinkVertexStep.arcNumber _ _ _ ((x.1, d), x.2)) qMap prog

/-- Append the `T.degree` terminal departure widths as the **very last `T.degree` registers** of
the program (emitting a final `.sum [r_d]` block of length `T.degree`). -/
noncomputable def VertexIteration.appendDepartureWidths {k n : ℕ}
    {L : Level n T.degree (T.inputLanes r k)} {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L F) (N : L.Network K)
    (x : Fin (T.outputBases k n) × BitString r)
    (qMap : T.HaloQuantity r k n → ℕ) (prog : List CompactReg) : List CompactReg :=
  let step : List CompactReg × List ℕ :=
    (List.finRange T.degree).foldl
      (fun acc d =>
        let (rd, p1) := history.emitDepartureArc v e N x qMap d acc.1
        (p1, acc.2 ++ [rd]))
      (prog, [])
  step.1 ++ step.2.map fun r => CompactReg.sum [r]

theorem VertexIteration.appendDepartureWidths_prefix {k n : ℕ}
    {L : Level n T.degree (T.inputLanes r k)} {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L F) (N : L.Network K)
    (x : Fin (T.outputBases k n) × BitString r)
    (qMap : T.HaloQuantity r k n → ℕ) (prog : List CompactReg) :
    prog <+: history.appendDepartureWidths v e N x qMap prog := by
  have hfold : ∀ (ds : List (Fin T.degree)) (p : List CompactReg) (rs : List ℕ),
      p <+: (ds.foldl (fun acc d =>
        let res := history.emitDepartureArc v e N x qMap d acc.1
        (res.2, acc.2 ++ [res.1])) (p, rs)).1 := by
    intro ds
    induction ds with
    | nil => intro p rs; exact List.prefix_refl p
    | cons d ds ih =>
      intro p rs
      have h1 : p <+: (history.emitDepartureArc v e N x qMap d p).2 := by
        cases history with
        | nil _ => exact emitReg_prefix ..
        | cons _ _ => exact VertexIteration.emitPosWidth_prefix ..
      exact h1.trans (ih _ _)
  unfold appendDepartureWidths
  exact (hfold (List.finRange T.degree) prog []).trans (List.prefix_append _ _)

theorem VertexIteration.appendDepartureWidths_length_le {k n : ℕ}
    {L : Level n T.degree (T.inputLanes r k)} {F : Level (T.outputBases k n) T.degree r}
    (history : VertexIteration T r k L F) (N : L.Network K)
    (x : Fin (T.outputBases k n) × BitString r)
    (qMap : T.HaloQuantity r k n → ℕ) (prog : List CompactReg) :
    (history.appendDepartureWidths v e N x qMap prog).length ≤ prog.length + 6 * T.degree := by
  have hfold : ∀ (ds : List (Fin T.degree)) (p : List CompactReg) (rs : List ℕ),
      let res := ds.foldl (fun acc d =>
        let r := history.emitDepartureArc v e N x qMap d acc.1
        (r.2, acc.2 ++ [r.1])) (p, rs)
      res.1.length ≤ p.length + 5 * ds.length ∧ res.2.length = rs.length + ds.length := by
    intro ds
    induction ds with
    | nil => intro p rs; simp
    | cons d ds ih =>
      intro p rs
      have h1 : (history.emitDepartureArc v e N x qMap d p).2.length ≤ p.length + 5 := by
        cases history with
        | nil _ => simp [emitDepartureArc, emitReg]
        | cons _ _ => exact VertexIteration.emitPosWidth_length_le ..
      obtain ⟨hl, hr⟩ := ih (history.emitDepartureArc v e N x qMap d p).2
        (rs ++ [(history.emitDepartureArc v e N x qMap d p).1])
      dsimp only [List.foldl_cons] at hl hr ⊢
      simp only [List.length_cons, List.length_append, List.length_nil] at hl hr ⊢
      omega
  obtain ⟨hl, hr⟩ := hfold (List.finRange T.degree) prog []
  unfold appendDepartureWidths
  simp only [List.length_append, List.length_map, List.length_finRange, List.length_nil,
    Nat.zero_add] at hl hr ⊢
  omega

/-- Every dependency of terminal departure arc `((x.1, d), x.2)` at block `k + 1` is already
listed in `history.quantities v e ∅ {x}`. -/
theorem VertexIteration.deps_departure_mem_quantities :
    ∀ {k n : ℕ} {L : Level n T.degree (T.inputLanes r (k + 1))}
      {F : Level (T.outputBases (k + 1) n) T.degree r}
      (history : VertexIteration T r (k + 1) L F)
      (x : Fin (T.outputBases (k + 1) n) × BitString r) (d : Fin T.degree)
      {p : T.HaloQuantity r (k + 1) n},
      p ∈ history.deps v e (.width (k + 1) 0 (ShrinkVertexStep.arcNumber _ _ _ ((x.1, d), x.2))) →
      p ∈ history.quantities v e ∅ {x}
  | 0, n, L, F, .cons block (.nil _), x, d, p, hp => by
    change p ∈ refreshDeps e block
      (ShrinkVertexStep.arcNumber (T.nextBases n) T.degree (T.inputLanes r 0) ((x.1, d), x.2)) at hp
    unfold refreshDeps at hp
    rw [decodeArc_arcNumber] at hp
    dsimp only at hp
    set y := ((RefreshNumbering.output block.middle T.graph v.portOrder v.loopless
      T.slots).edges.symm ((x.1, d), x.2)).1.1
    have hy : y ∈ block.regions ∅ {x} := by
      have hsrc := (RefreshNumbering.output block.middle T.graph v.portOrder v.loopless
        T.slots).source_eq
        ((RefreshNumbering.output block.middle T.graph v.portOrder v.loopless T.slots).edges.symm
          ((x.1, d), x.2))
      rw [Equiv.apply_symm_apply] at hsrc
      have hy_eq : y = ((RefreshNumbering.output block.middle T.graph v.portOrder v.loopless
          T.slots).nodes.symm x).1 := by
        have hnode := congrArg
          (fun z => ((RefreshNumbering.output block.middle T.graph v.portOrder v.loopless
            T.slots).nodes.symm z).1) hsrc
        have hnode' : ((RefreshNumbering.output block.middle T.graph v.portOrder v.loopless
            T.slots).nodes.symm x).1 = y := by
          change ((RefreshNumbering.output block.middle T.graph v.portOrder v.loopless
            T.slots).nodes.symm x).1 = _ at hnode
          simpa only [Equiv.symm_apply_apply] using hnode
        exact hnode'.symm
      rw [hy_eq]
      exact block.mem_regions_of_mem (Set.mem_singleton x)
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
      obtain ⟨a', ha', rfl⟩ := mem_arcNums.mp ha
      refine (VertexIteration.mem_quantities v e (.cons block (.nil _)) ∅ {x} _).mpr (Or.inr ?_)
      simp only [VertexIteration.widthList, VertexIteration.need]
      refine List.mem_append_left _ (List.mem_map.mpr ⟨(T.degrees.length, _), ?_, rfl⟩)
      exact block.shrinking.length_mem_widthList
        (arcNumber_mem_arcNums (block.regionArcs_subset_midArcs hy ha'))
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
      obtain ⟨⟨p', dir'⟩, _, rfl⟩ := List.mem_map.mp hw
      refine (VertexIteration.mem_quantities v e (.cons block (.nil _)) ∅ {x} _).mpr (Or.inl ?_)
      refine List.mem_map_of_mem
        ((VertexIteration.mem_wordList v e (.cons block (.nil _)) ∅ {x} _).mpr ?_)
      refine Or.inl ⟨_, Or.inr ⟨(y, p', dir'), ⟨?_, Set.mem_univ _⟩, rfl⟩, rfl⟩
      exact hy
  | k + 1, n, L, F, .cons block rest, x, d, p, hp => by
    simp only [VertexIteration.deps, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_and,
      ite_false] at hp
    obtain ⟨p', hp', rfl⟩ := List.mem_map.mp hp
    have ih := deps_departure_mem_quantities rest x d hp'
    rcases (rest.mem_quantities v e ∅ {x} p').mp ih with h | h
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      have hw' := (rest.mem_wordList v e ∅ {x} w).mp hw
      refine ((VertexIteration.cons block rest).mem_quantities v e ∅ {x} _).mpr (Or.inl ?_)
      refine List.mem_map_of_mem
        (((VertexIteration.cons block rest).mem_wordList v e ∅ {x} _).mpr ?_)
      exact Or.inr ⟨w, hw', rfl⟩
    · refine ((VertexIteration.cons block rest).mem_quantities v e ∅ {x} _).mpr (Or.inr ?_)
      exact List.mem_append_right _ (List.mem_map_of_mem h)

/-- Helper: stage `(k, 0)` width of a depth-`k` `SelectedBlocks` equals `output.width`. -/
theorem SelectedBlocks.widthAt_terminal :
    ∀ {k n : ℕ} {L : Level n T.degree (T.inputLanes r k)}
      {F : Level (T.outputBases k n) T.degree r} {history : VertexIteration T r k L F}
      {N : L.Network K} {M : F.Network K} {tape : T.IterationTape r k n}
      (sel : SelectedBlocks v r history N M tape) (arc : Arc (T.outputBases k n) T.degree r),
      sel.widthAt k 0 (ShrinkVertexStep.arcNumber _ _ _ arc) = M.width arc
  | 0, _, _, _, _, _, _, _, .nil .., arc => by
    change (if (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 then widthNum _ _ else 0) = _
    rw [ite_eq_left ⟨rfl, rfl⟩]
    exact widthNum_arcNumber _ arc
  | _ + 1, _, _, _, _, _, _, _, .cons _ _ _ later, arc =>
    widthAt_terminal later arc

/-- **The final `T.degree` registers of `appendDepartureWidths` hold the exact terminal departure
widths `M.width ((x.1, d), x.2)`**. -/
theorem VertexIteration.runCompactRegs_appendDepartureWidths {k n W Wd : ℕ}
    {L : Level n T.degree (T.inputLanes r k)} {F : Level (T.outputBases k n) T.degree r}
    {history : VertexIteration T r k L F} {N : L.Network K} {M : F.Network K}
    {tape : T.IterationTape r k n} (sel : SelectedBlocks v r history N M tape)
    (hW : ∀ a, N.width a ≤ W) (hfits : TapeFits v e r k n Wd tape)
    (x : Fin (T.outputBases k n) × BitString r)
    {bound : ℕ} (hbound : qtyCeiling T k W Wd ≤ bound)
    {input : List Bool} {prog : List CompactReg} {qMap : T.HaloQuantity r k n → ℕ}
    (hq : ∀ q ∈ history.quantities v e ∅ {x},
      qMap q < prog.length ∧
      (runCompactRegs bound input prog).getD (qMap q) 0 = sel.value e q) :
    let prog' := history.appendDepartureWidths v e N x qMap prog
    T.degree ≤ prog'.length ∧
    ∀ d : Fin T.degree,
      (runCompactRegs bound input prog').getD (prog'.length - T.degree + d.val) 0 =
        M.width ((x.1, d), x.2) := by
  let Wmax := T.fieldGrowth ^ k * (W + 1)
  let WordMax := 2 ^ (stageBits T Wd + k * growthBits T)
  have hwMax : ∀ b s a, sel.widthAt b s a ≤ Wmax := sel.widthAt_le hW
  have hwordMax : ∀ w, tapeWord v e tape w ≤ WordMax := fun w =>
    (tapeWord_lt_of_tapeFits hfits w).le
  have hmax : max Wmax WordMax ≤ bound := (max_le_qtyCeiling T k W Wd).trans hbound
  have hMle : ∀ d : Fin T.degree, M.width ((x.1, d), x.2) ≤ bound := fun d => by
    have h1 := SelectedBlocks.widthAt_terminal v sel ((x.1, d), x.2)
    have h2 : M.width ((x.1, d), x.2) ≤ Wmax := h1 ▸ hwMax k 0 _
    exact h2.trans ((le_max_left _ _).trans hmax)
  have hemit : ∀ (d : Fin T.degree) (p : List CompactReg), prog <+: p →
      let r := history.emitDepartureArc v e N x qMap d p
      r.1 < r.2.length ∧
      (runCompactRegs bound input r.2).getD r.1 0 = M.width ((x.1, d), x.2) := by
    intro d p hp
    cases sel with
    | nil N tape =>
      refine ⟨emitReg_lt .., ?_⟩
      exact getD_runCompactRegs_append_last rfl (hMle d)
    | @cons k' _ _ _ _ block rest _ _ _ _ choice words shrinking later =>
      refine ⟨VertexIteration.emitPosWidth_lt .., ?_⟩
      have hwidth := SelectedBlocks.widthAt_terminal v
        (SelectedBlocks.cons choice words shrinking later) ((x.1, d), x.2)
      rw [← hwidth]
      refine VertexIteration.emitPosWidth_sound v e
        (SelectedBlocks.cons choice words shrinking later) (k' + 1) 0
        (ShrinkVertexStep.arcNumber _ _ _ ((x.1, d), x.2)) (by omega) qMap
        (fun q' hq' => ?_) hwMax hwordMax hbound
      have hmem := VertexIteration.deps_departure_mem_quantities v e (.cons block rest) x d hq'
      have h1 := hq q' hmem
      refine ⟨h1.1.trans_le hp.length_le, (getD_runCompactRegs_of_prefix hp h1.1).trans h1.2, ?_⟩
      cases q' with
      | word w => exact (hwordMax w).trans (le_max_right ..)
      | width b' s' a' => exact (hwMax b' s' a').trans (le_max_left ..)
  have hfold : ∀ (ds : List (Fin T.degree)) (p : List CompactReg) (rs : List ℕ),
      prog <+: p →
      let res := ds.foldl (fun acc d =>
        let r := history.emitDepartureArc v e N x qMap d acc.1
        (r.2, acc.2 ++ [r.1])) (p, rs)
      p <+: res.1 ∧ res.2.length = rs.length + ds.length ∧
      (∀ i (hi : i < ds.length),
        res.2.getD (rs.length + i) 0 < res.1.length ∧
        (runCompactRegs bound input res.1).getD (res.2.getD (rs.length + i) 0) 0 =
          M.width ((x.1, ds[i]), x.2)) := by
    intro ds
    induction ds with
    | nil =>
      intro p rs _
      exact ⟨List.prefix_refl p, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | cons d ds ih =>
      intro p rs hp
      have h1_pref : p <+: (history.emitDepartureArc v e N x qMap d p).2 := by
        cases history with
        | nil _ => exact emitReg_prefix ..
        | cons _ _ => exact VertexIteration.emitPosWidth_prefix ..
      have h1 := hemit d p hp
      set p1 := (history.emitDepartureArc v e N x qMap d p).2
      set r1 := (history.emitDepartureArc v e N x qMap d p).1
      obtain ⟨h2_pref, h2_len, h2_vals⟩ := ih p1 (rs ++ [r1]) (hp.trans h1_pref)
      refine ⟨h1_pref.trans h2_pref, (by
        dsimp only [List.foldl_cons]
        rw [h2_len]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega), fun i hi => ?_⟩
      cases i with
      | zero =>
        have hpref_rs : ∀ (l : List (Fin T.degree)) (q : List CompactReg) (acc : List ℕ),
            acc <+: (l.foldl (fun a d' =>
              let r := history.emitDepartureArc v e N x qMap d' a.1
              (r.2, a.2 ++ [r.1])) (q, acc)).2 := by
          intro l
          induction l with
          | nil => intro _ acc; exact List.prefix_refl acc
          | cons _ l' ihl => intro _ acc; exact (List.prefix_append acc _).trans (ihl _ _)
        have hp' := hpref_rs ds p1 (rs ++ [r1])
        have hget : (ds.foldl (fun acc d' =>
              let r := history.emitDepartureArc v e N x qMap d' acc.1
              (r.2, acc.2 ++ [r.1])) (p1, rs ++ [r1])).2.getD (rs.length + 0) 0 = r1 := by
          have hlt : rs.length + 0 < (rs ++ [r1]).length := by simp
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlt.trans_le hp'.length_le),
            Option.getD_some, ← List.IsPrefix.getElem hp' hlt]
          simp [List.getElem_append_right]
        dsimp only [List.foldl_cons]
        rw [hget]
        exact ⟨h1.1.trans_le h2_pref.length_le,
          (getD_runCompactRegs_of_prefix h2_pref h1.1).trans h1.2⟩
      | succ i' =>
        have hi' : i' < ds.length := by simpa using hi
        have hv := h2_vals i' hi'
        dsimp only [List.foldl_cons]
        have hidx_eq : rs.length + (i' + 1) = (rs ++ [r1]).length + i' := by simp; omega
        rw [hidx_eq]
        exact hv
  obtain ⟨hpref_f, hlen_f, hvals_f⟩ := hfold (List.finRange T.degree) prog []
    (List.prefix_refl prog)
  set step := (List.finRange T.degree).foldl
    (fun acc d =>
      let r := history.emitDepartureArc v e N x qMap d acc.1
      (r.2, acc.2 ++ [r.1])) (prog, [])
  have hstepLen : step.2.length = T.degree := by simpa using hlen_f
  unfold appendDepartureWidths
  dsimp only
  refine ⟨by rw [List.length_append, List.length_map, hstepLen]; exact Nat.le_add_left ..,
    fun d => ?_⟩
  have hlenTot : (step.1 ++ step.2.map fun r => CompactReg.sum [r]).length =
      step.1.length + T.degree := by simp [hstepLen]
  have hidx : (step.1 ++ step.2.map fun r => CompactReg.sum [r]).length - T.degree + d.val =
      step.1.length + d.val := by omega
  rw [hidx]
  have hlt : step.1.length + d.val < (step.1 ++ step.2.map fun r => CompactReg.sum [r]).length := by
    omega
  rw [getD_runCompactRegs bound input _ hlt]
  have hget : (step.1 ++ step.2.map fun r => CompactReg.sum [r])[step.1.length + d.val]'hlt =
      CompactReg.sum [step.2.getD d.val 0] := by
    rw [List.getElem_append_right (Nat.le_add_right step.1.length d.val)]
    simp only [Nat.add_sub_cancel_left, List.getElem_map]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hget]
  have htake : step.1 <+: (step.1 ++ step.2.map fun r => CompactReg.sum [r]).take
      (step.1.length + d.val) := by
    refine ⟨(step.2.map fun r => CompactReg.sum [r]).take d.val, ?_⟩
    simp [List.take_append]
  have hv := hvals_f d.val (by simp)
  have hval_d : step.2.getD d.val 0 < step.1.length ∧
      (runCompactRegs bound input step.1).getD (step.2.getD d.val 0) 0 =
        M.width ((x.1, d), x.2) := by
    simpa [List.getElem_finRange] using hv
  have heval : (CompactReg.sum [step.2.getD d.val 0]).evalRaw input
      (runCompactRegs bound input
        ((step.1 ++ step.2.map fun r => CompactReg.sum [r]).take (step.1.length + d.val))) =
      M.width ((x.1, d), x.2) := by
    simp only [CompactReg.evalRaw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero]
    rw [getD_runCompactRegs_of_prefix htake hval_d.1, hval_d.2]
  rw [heval, min_eq_right (hMle d)]

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

end
