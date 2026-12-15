/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingBlock
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeGuardedRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockOutput
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Deciding shrinking and refresh on the physical block tapes

After the final numbered route the checker allocates the maxima, copy counts and dense
demands of its refresh scan. Every retained shrinking record remains available on success.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock PortRefresh RotationMap
open RefreshNumbering BundlePlan BundlePlan.NativeRegionAdmission

/-- Public refresh scratch starts immediately after the complete terminal graph. -/
def refreshArrays (a : Arena) : NativeRegionScan.Arrays := ⟨a.widths, a.routes, a.routes + a.count⟩

def refreshCopies (a : Arena) (n r : ℕ) := (refreshArrays a).maxima + n * 2 ^ r
def refreshDemands (a : Arena) (n r : ℕ) := refreshCopies a n r + n * 2 ^ r

/-- The same uniform capacity is sufficient for every candidate in the block. -/
def RefreshRoom (w n p r edges degree B s C W raw maxTable : ℕ) (rate : ℚ) (a : Arena) : Prop :=
  Fits w (W + 1) ∧ NativeTableAdmission.Capacity w (2 ^ p) edges degree B s C (W + 1)
    (refreshDemands a n r + (n * 2 ^ r) * (2 * (2 ^ p * 2 ^ p)))
    (raw + (n * 2 ^ r) * (2 ^ p * edges)) W maxTable rate

/-- Image of the terminal graph and all rows of the selected shrinking path. -/
structure TerminalImage {K : Type} [Field K] (S : ShrinkGrid K) {p r j n : ℕ} {js : List ℕ}
    {A : Level n (2 ^ j) (laneBits p r (j :: js))}
    {F : Level (beforeRefresh (j :: js) n) (2 ^ p) (p + r)}
    (path : ShrinkVertexHistory p r (j :: js) A F) (N : A.Network K) (M : F.Network K)
    (c : Cursor) (mem : ℕ → ℕ) : Prop where
  widths : ∀ e, mem ((finalArena S p r js n j c).widths + (arcNumber _ _ _ e).val) = M.width e
  routes : ∀ e, mem ((finalArena S p r js n j c).routes + (arcNumber _ _ _ e).val) =
    (arcNumber _ _ _ (F.route e)).val
  retained : Retained S path N M c mem

theorem keep_image {K : Type} [Field K] (S : ShrinkGrid K) {p r j n : ℕ} {js : List ℕ}
    {A : Level n (2 ^ j) (laneBits p r (j :: js))}
    {F : Level (beforeRefresh (j :: js) n) (2 ^ p) (p + r)}
    (path : ShrinkVertexHistory p r (j :: js) A F) (N : A.Network K) (M : F.Network K)
    (c : Cursor) {old newMem : ℕ → ℕ} (image : TerminalImage S path N M c old)
    (frame : ∀ addr < (refreshArrays (finalArena S p r js n j c)).maxima, newMem addr = old addr) :
    TerminalImage S path N M c newMem := by
  obtain ⟨count, sep, _⟩ := final_layout S p r js n j c
  let a := finalArena S p r js n j c
  change a.widths + a.count = a.routes at sep
  change ∀ addr < a.routes + a.count, _ at frame
  have bound (e : Arc (beforeRefresh (j :: js) n) (2 ^ p) (p + r)) :
      (arcNumber _ _ _ e).val < a.count := count.symm ▸ (arcNumber _ _ _ e).isLt
  refine ⟨fun e => (frame _ (by have := bound e; change a.widths + _ < _; omega)).trans
    (image.widths e), fun e => (frame _ (by have := bound e; change a.routes + _ < _; omega)).trans
    (image.routes e), ?_⟩
  cases path with
  | cons step after => exact retained_of_frame S p r js step after N M c frame image.retained

/-- Guard an entire nonempty shrinking program with its dependent refresh test. -/
theorem decide_refresh {i t : Params}
    {program : (p j : ℕ) → (js : List ℕ) → Code .exact (size i t js)}
    {js : List ℕ} (machine : Decides i t program js)
    {K D I : Type} [Field K] [Fintype D] (S : ShrinkGrid K)
    {p r n j B s degree C shapes w raw : ℕ} {rate : ℚ} {G : RotationMap (Fin (2 ^ p)) D}
    {table : (z : RefreshTie (Fin (2 ^ p)) → Fin (B + 1)) →
      RefreshTable G (fun a => s * (z a).val) K}
    {A : Level n (2 ^ j) (laneBits p r (j :: js))}
    {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD p) (laneBits p r js)}
    (c : Cursor) (source : ShrinkVertexStep A B₀) (N : A.Network K)
    {F : I → Level (beforeRefresh (j :: js) n) (2 ^ p) (p + r)} {M : (v : I) → (F v).Network K}
    {paths : (v : I) → ShrinkVertexHistory p r (j :: js) A (F v)}
    {codec : PayloadCodec (guessRows p r (j :: js) n) I}
    (decision : ShrinkDecisionTree S p r (j :: js) A N I F M paths codec) {J : I → Type}
    (idx : ∀ v, (plan (F v) (M v)).RawIndex table degree rate C (J v))
    (e : D ≃ Fin (Fintype.card D)) (mem : ℕ → ℕ) :
    let nodes := beforeRefresh (j :: js) n
    let a := finalArena S p r js n j c
    let T := refreshArrays a
    let W := (S.fieldFactor + 1) ^ (j :: js).length * (c.widthBound + 1)
    let x : Data (size i t js) := ⟨args S i t p r shapes js n j c, mem⟩
    let check := RefreshNumbering.NativeGraphAdmission.initial T nodes p r B s degree C
      (Fintype.card D) W raw (refreshCopies a nodes r) (refreshDemands a nodes r) rate mem
    let tape := NativeCheckedTape.words (guessRows p r (j :: js) n) c.guesses mem
    let words := RefreshNumbering.NativeGraphAdmission.rawWords nodes p r e raw mem
    let decoder := (SelectionDecoder.shrinking codec).pair fun v => SelectionDecoder.refresh (idx v)
    Inputs S c source N shapes mem → GridBounds S w → Room S w p r js n j c →
    c.guesses + guessRows p r (j :: js) n * 8 ≤ c.base → x.Bounded w →
    raw + nodes * 2 ^ r * (2 ^ p * Fintype.card D) ≤ c.base →
    (∀ v b, (M v).width b ≤ W) → 0 < degree → s * B ≠ 0 →
    RefreshRoom w nodes p r (Fintype.card D) degree B s C W raw
      (Finset.univ.sup fun dir => (table dir).bound) rate a →
    ∃ z, ExecWithin w (RefreshNumbering.NativeGraphAdmission.guarded (program p j js) (flag i t js)
        p B (fun dir => (table dir).bound)) (NativeOrdered.banks x check.regs) z
        (ticks i t p r js n j + (if (codec.read tape).isSome then
          RefreshNumbering.NativeGraphAdmission.time nodes p r B (Fintype.card D) + 2 else 3)) ∧
      z.regs ((flag i t js).castAdd 114) = (decoder.read (tape, words)).isSome.toNat ∧
      (∀ addr < c.base, z.mem addr = mem addr) ∧ ∀ v, decoder.read (tape, words) = some v →
        TerminalImage S (paths v.1) N (M v.1) c z.mem := by
  intro nodes a T W x check tape words decoder input grid room guessEnd fit rawEnd bounds pos den
    cap
  obtain ⟨y, run, bit, old, images⟩ :=
    machine S w p r shapes c source N decision mem input grid room guessEnd fit
  obtain ⟨count, sep, lower⟩ := final_layout S p r js n j c
  change a.count = nodes * 2 ^ p * 2 ^ (p + r) at count
  change a.widths + a.count = a.routes at sep
  change c.base ≤ a.routes at lower
  have below : c.base ≤ T.maxima := lower.trans (Nat.le_add_right ..)
  obtain ⟨z, both, verdict, kept⟩ := RefreshNumbering.NativeGraphAdmission.after_prefix (n := nodes)
    M idx e T
    (refreshDemands a nodes r) raw (refreshCopies a nodes r) W (SelectionDecoder.shrinking codec)
    tape (flag i t js) run bit (fun v hv => (images v hv).1) (fun v hv => (images v hv).2.1)
    (by
      intro region edge
      have hr := (regionIndex nodes r region).isLt
      have he := (arcOrder e edge).isLt
      have stop := Nat.mul_le_mul_right (2 ^ p * Fintype.card D) hr
      rw [Nat.succ_mul] at stop
      apply old
      omega)
    ⟨by change a.widths + _ ≤ a.routes + a.count; omega,
      by change a.routes + _ ≤ a.routes + a.count; omega⟩
    (rawEnd.trans below) (le_refl _) (le_refl _) bounds pos den cap.1 cap.2
  refine ⟨z, both, verdict, fun addr ha => (kept addr (.inl (ha.trans_le below))).trans
    (old addr ha), ?_⟩
  intro v hv
  have first := ((SelectionDecoder.shrinking codec).pair_read_some
    (fun k => SelectionDecoder.refresh (idx k)) tape words v).mp hv
  obtain ⟨ws, rs, rows⟩ := images v.1 first.1
  exact keep_image S (paths v.1) N (M v.1) c ⟨ws, rs, rows⟩ (fun addr ha => kept addr (.inl ha))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
