/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCheckedWriter
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingPortBlock
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationStage
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTableHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTables
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShapeHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Restoring the graph of an admitted shrinking and refresh pair

The refresh writer runs only for the index decoded on the actual raw tape. Its target arrays
are the same workspace used for the next compressor block.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock PortRefresh RotationMap
open RefreshNumbering BundlePlan BundlePlan.NativeRegionAdmission

/-- The first template writer starts with zero in its value register. -/
abbrev writerZero : Fin 93 := Fin.castAdd 87 (Fin.castAdd 3 (1 : Fin 3))

/-- All register words of the output writer are fixed before the candidate is read. -/
theorem writer_regs (work : RefreshWorkspace) (n p r d edges B s external : ℕ) (mem : ℕ → ℕ) :
    (NativePortTables.handoffInitial work.arrays work.maxima work.inputs n p r d edges B s external
      mem).regs = (NativePortTables.handoffInitial work.arrays work.maxima work.inputs n p r d
        edges B s external (fun _ => 0)).regs := by rfl

private theorem workspace_layout (a : Arena) {n p r d edges raw : ℕ}
    (count : a.count = n * 2 ^ p * 2 ^ (p + r)) (sep : a.widths + a.count = a.routes)
    (rawEnd : raw + n * 2 ^ r * (2 ^ p * edges) ≤ a.routes + a.count) :
    let work := workspace a n p r d edges raw
    NativePortTables.HandoffLayout work.arrays work.maxima work.inputs n p r d edges ∧
      NativeIndexedPayload.Layout work.inputs work.arrays.widths n p r edges ∧
      NativeHandoff.Layout work.arrays n p r d edges := by
  intro work
  refine ⟨⟨?_, ?_, ?_, le_refl _, le_refl _, le_refl _⟩,
    ⟨le_refl _, ?_, le_refl _⟩, ⟨⟨?_, ?_, ?_, le_refl _⟩, ?_, ?_, le_refl _⟩⟩ <;>
    dsimp only [work, workspace] <;> omega

/-- Actual memory produced by the admitted refresh writer. -/
structure Restored {K D : Type} [Field K] [Fintype D] {p n r j d pad : ℕ} {js : List ℕ}
    (S : ShrinkGrid K) {A : Level n (2 ^ j) (laneBits p r (j :: js))}
    {F : Level (beforeRefresh (j :: js) n) (2 ^ p) (p + r)}
    (path : ShrinkVertexHistory p r (j :: js) A F) (N : A.Network K) (M : F.Network K)
    (ports : RotationMap (Fin (2 ^ p)) D) (hp : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d)
    (term : (plan F M).PortTerm (G := ports) (K := K)) (e : D ≃ Fin (Fintype.card D))
    (c : Cursor) (work : RefreshWorkspace) (mem : ℕ → ℕ) : Prop where
  templates : NativePortTables.Stored ports slots e work.arrays mem
  selected : NativeWidths.Selected term e work.arrays.widths mem
  widths : ∀ a, mem (work.arrays.widths.width + (arcNumber _ _ _ a).val) =
    (termNetwork F M hp nl slots term).width a
  routes : ∀ a, mem (work.arrays.routes.route + (arcNumber _ _ _ a).val) =
    (arcNumber _ _ _ ((F.refresh ports hp nl slots).route a)).val
  terminal : TerminalImage S path N M c mem

-- Specialize the two equivalent port numberings at each admitted dependent pair.
/-- Dispatch the concrete refresh writer after an all-tape decision and preserve its bit. -/
theorem restore {K D I : Type} [Field K] [Fintype D] {J : I → Type} (S : ShrinkGrid K)
    {n p r j d pad raw B s C w k u W : ℕ} {rate : ℚ} {js : List ℕ}
    {A : Level n (2 ^ j) (laneBits p r (j :: js))}
    {F : I → Level (beforeRefresh (j :: js) n) (2 ^ p) (p + r)}
    (paths : (v : I) → ShrinkVertexHistory p r (j :: js) A (F v)) (N : A.Network K)
    (M : (v : I) → (F v).Network K)
    (ports : RotationMap (Fin (2 ^ p)) D) (hp : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v)
    (slots : Slot D pad ≃ Fin d) (e : D ≃ Fin (Fintype.card D))
    {table : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) →
      RefreshTable ports (fun a => s * (z a).val) K}
    (idx : ∀ v, (plan (F v) (M v)).RawIndex table d rate C (J v))
    (term : (v : I) → J v → (plan (F v) (M v)).PortTerm (G := ports) (K := K))
    (indexed : ∀ v z, (term v z).IndexedPayload d B s rate C)
    (rows : ∀ v z region edge, (((indexed v z).indices region).val edge).val =
      ((idx v).rows z region).val edge)
    (c : Cursor) (codec : PayloadCodec (guessRows p r (j :: js) n) I)
    {machine : Code .exact k} (flag : Fin k) {x y : Data k} (run : ExecWithin w machine x y u) :
    let nodes := beforeRefresh (j :: js) n
    let a := finalArena S p r js n j c
    let work := workspace a nodes p r d (Fintype.card D) raw
    let regs := (NativePortTables.handoffInitial work.arrays work.maxima work.inputs nodes p r
      d (Fintype.card D) B s (slots (.inl ())).val x.mem).regs
    let tape := NativeCheckedTape.words (guessRows p r (j :: js) n) c.guesses x.mem
    let words := RefreshNumbering.NativeGraphAdmission.rawWords nodes p r e raw x.mem
    let choice := ((SelectionDecoder.shrinking codec).pair
      (fun v => SelectionDecoder.refresh (idx v))).read (tape, words)
    y.regs flag = choice.isSome.toNat → (∀ b < c.base, y.mem b = x.mem b) →
    (∀ v : Sigma J, choice = some v → TerminalImage S (paths v.1) N (M v.1) c y.mem) →
    raw + nodes * 2 ^ r * (2 ^ p * Fintype.card D) ≤ c.base → s * B ≠ 0 →
    (∀ v b, (M v).width b ≤ W) →
    Fits w (NativeShape.wordEnvelope work.arrays nodes p r d (Fintype.card D) B s W) →
    (∀ v z b, Fits w ((termNetwork (F v) (M v) hp nl slots (term v z)).width b)) →
    ∃ last, ExecWithin w (NativeCheckedWriter.code machine flag
        (NativePortTables.handoffCode ports slots e) writerZero) (NativeOrdered.banks x regs) last
        (u + (if choice.isSome then refreshTime p d (Fintype.card D) nodes r + 1 else 3)) ∧
      last.regs (flag.castAdd 93) = choice.isSome.toNat ∧ (∀ b < c.base, last.mem b = x.mem b) ∧
      ∀ v : Sigma J, choice = some v →
        Restored S (paths v.1) N (M v.1) ports hp nl slots (term v.1 v.2) e c work last.mem := by
  intro nodes a work regs tape words choice bit frame image rawEnd den bounded room fields
  obtain ⟨count, sep, lower⟩ := final_layout S p r js n j c
  change a.count = nodes * 2 ^ p * 2 ^ (p + r) at count
  change a.widths + a.count = a.routes at sep
  change c.base ≤ a.routes at lower
  have before : c.base ≤ a.routes + a.count := lower.trans (Nat.le_add_right ..)
  have base : work.arrays.widths.template = a.routes + a.count := by
    change a.routes + (nodes * 2 ^ p * 2 ^ (p + r)) = _
    rw [count]
  obtain ⟨inputs, shape, layout⟩ := workspace_layout a count sep (rawEnd.trans before)
  let P (v : Sigma J) (m : ℕ → ℕ) :=
    Restored S (paths v.1) N (M v.1) ports hp nl slots (term v.1 v.2) e c work m ∧
    ∀ b < c.base, m b = x.mem b
  have ref : regs writerZero = 0 := by
    simp only [regs, writerZero, NativePortTables.handoffInitial, NativePortTables.initial,
      NativeOrdered.banks, Fin.append_left]
    rfl
  obtain ⟨z, both, verdict, skipped, success⟩ := NativeCheckedWriter.exec flag writerZero regs
    run ref choice bit P (by
      rintro ⟨v, z⟩ hit
      have pair := ((SelectionDecoder.shrinking codec).pair_read_some
        (fun i => SelectionDecoder.refresh (idx i)) tape words ⟨v, z⟩).mp hit
      have rawEq := (SelectionDecoder.refresh (idx v)).write_read words z pair.2
      have original := image ⟨v, z⟩ hit
      obtain ⟨last, written, templates, selected, ws, rs, kept⟩ :=
        NativePortTables.handoff_exec (F v) (M v) ports hp nl slots (term v z) (indexed v z) e
          work.arrays work.maxima W work.inputs y.mem inputs shape layout (by
            intro baseVertex g port edge
            let region := regionIndex nodes r (baseVertex, g)
            let arc := arcOrder e (port, edge)
            have bound := Nat.mul_le_mul_right (2 ^ p * Fintype.card D) region.isLt
            rw [Nat.succ_mul] at bound
            have col := arc.isLt
            have addr : raw + region.val * (2 ^ p * Fintype.card D) + arc.val < c.base := by omega
            have cell := (frame _ addr).trans
              ((congrFun (congrFun rawEq (baseVertex, g)) (port, edge)).symm.trans
                (rows v z (baseVertex, g) (port, edge)).symm)
            have arcVal : arc.val = port.val * Fintype.card D + (e edge).val := by
              change (finProdFinEquiv (port, e edge)).val = _
              simp only [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
            rw [arcVal, show region.val = NativeIndexedPayload.regionNumber baseVertex g from
              regionIndex_val ..] at cell
            rw [show work.inputs.indices = raw from rfl]
            simpa only [Nat.add_assoc] using cell)
          original.widths original.routes den (bounded v) room (fields v z)
      refine ⟨last, written, ⟨templates, selected, ws, rs, keep_image S (paths v) N (M v) c
        original (fun addr ha => kept addr (base.symm ▸ ha))⟩, fun b hb =>
          (kept b (base.symm ▸ hb.trans_le before)).trans (frame b hb)⟩)
  refine ⟨z, both, verdict, ?_, fun v hv => (success v hv).1⟩
  cases h : choice with
  | none => exact fun b hb => (congrFun (skipped h) b).trans (frame b hb)
  | some v => exact (success v h).2

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
