/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMotifArc
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkFieldBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePieceAssembly
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePayloadLevel

/-!
# Admitting a shrinking-level tape directly from the numbered graph

The first register bank builds the physical motif descriptors from graph arrays and incoming
widths. The second scans those descriptors together with the raw guesses. Its verdict recognizes
the indexed children even when the expansion is empty.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeGraphAdmission

open WordRAM SixPartyLayout ShrinkVertexStep

/-- Only the eleven public level arguments are supplied to the admission bank. -/
def regs {K : Type} (S : ShrinkGrid K) (m : ℕ) (T : NativePayloadLevel.Tables) : Fin 53 → ℕ :=
  fun k => if h : k.val - 38 < 11 then
    NativePayloadLevel.arguments S m T ⟨k.val - 38, h⟩ else 0

/-- Both demand widths stored in each physical four-word motif descriptor. -/
structure DemandImage {m : ℕ} (value : Fin m → Demand → ℕ) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  ab : ∀ i, mem (base + i.val * 4 + 1) = value i .ab
  cd : ∀ i, mem (base + i.val * 4 + 3) = value i .cd

/-- Keep both demand columns when a subsequent stage preserves the descriptor prefix. -/
theorem DemandImage.congr_prefix {m : ℕ} {value : Fin m → Demand → ℕ}
    {base : ℕ} {mem next : ℕ → ℕ} (image : DemandImage value base mem)
    (keep : ∀ a < base + m * 4, next a = mem a) : DemandImage value base next := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · exact (keep _ (by have := i.isLt; omega)).trans (image.ab i)
  · exact (keep _ (by have := i.isLt; omega)).trans (image.cd i)

/-- A graph-admission program with the specified predicate on its result register. -/
def Builder (k C : ℕ) (program : Code .exact ((NativeOrdered.Registers k + 23) + 53))
    (verdict : {K I : Type} → {S : ShrinkGrid K} → {m : ℕ} →
      S.GuessIndex m I → PayloadTape m → ℕ → Prop) : Prop :=
  ∀ {K I : Type} (S : ShrinkGrid K) {n j r out w base wb R guesses shapes : ℕ}
      {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
      (T : Tables) (step : ShrinkVertexStep A B) (N : A.Network K) (mem : ℕ → ℕ),
      let src := arcCount n j r
      let bundles := bundleCount n j r
      let q := Geometry.quarter (2 ^ j)
      let m := bundles * (3 * q)
      let dst := base + 2 * src + bundles + 2 * src + src + src
      let L : NativePayloadLevel.Tables := ⟨dst, guesses, shapes, dst + m * 4⟩
      ∀ (idx : S.GuessIndex m I),
      (∀ t, idx.demand t = (relativeBundleOrder step.geometry).demandAt
        (step.inputNetwork N).width (step.motifAt t)) →
      (∀ z, Fits w (mem z)) → T.Allocated n (2 ^ j) base → T.Holds step mem →
      wb + src ≤ base → (∀ e : Fin src, mem (wb + e.val) = N.width ((arcNumber n _ _).symm e)) →
      (∀ e, N.width e ≤ R) → Fits w (q * R) → Fits w (2 ^ shrinkBits j r) →
      Fits w (4 * (3 * q)) → Fits w 80 → guesses + m * 8 ≤ base →
      shapes + (S.resolution + 1) * (S.resolution + 1) ≤ base →
      NativeGridAdmission.Holds S.resolution (fun z => (S.shape z).bound) shapes mem →
      0 < S.resolution → 0 < S.power → Fits w (S.power * S.resolution) →
      Fits w (L.widths + m * 8) →
      (let W := (R + 1) * S.fieldFactor
       let D := 4 * R ^ 2
       Fits w W ∧ Fits w D ∧
         Fits w (31 * S.rate.den * (82 * W ^ 2) + 80 * (-S.rate.num).toNat * D) ∧
         Fits w (80 * S.rate.num.toNat * D + 80 * S.rate.den * S.allowance)) →
      let words (i : Fin m) (c : Fin 8) := mem (guesses + i.val * 8 + c.val)
      ∃ y, ExecWithin w program
          (NativeOrdered.banks (NativePieceTable.initial k T n j r base wb mem) (regs S m L)) y
          (C * (src + bundles + 1) + (59 * src + 2) + ((13 * bundleStride j + 24) * src + 5) +
            (bundles * (8 * q + 25 * (3 * q) + 17) + 8) + (225 * m + 7)) ∧
        verdict idx words (y.regs (Fin.natAdd _ NativePayloadLevel.result)) ∧
        (∀ (i : Fin m) (c : Fin 8), let u := gridCopies (idx.demand i) S.resolution S.power
          y.mem (L.widths + i.val * 8 + c.val) = u * S.power +
            if words i c ≤ u * (S.shape (idx.direction i)).bound then words i c else 0) ∧
        (∀ t : Fin m, y.mem (dst + t.val * 4 + 2) =
          (arcNumber n _ _ (step.motifArc (step.motifAt t))).val) ∧
        DemandImage idx.demand dst y.mem ∧
        NativePieceTable.PieceImage step N dst y.mem ∧
        ∀ z < base, y.mem z = mem z


/-- One fixed machine constructs the graph descriptors, tests the guesses, writes all announced
widths and returns the acceptance bit in its last register bank. -/
theorem exists_deciding_builder : ∃ (k C : ℕ)
    (p : Code .exact ((NativeOrdered.Registers k + 23) + 53)),
    Builder k C p fun idx words result =>
      result = ((PayloadCodec.ofIndex idx).read words).isSome.toNat := by
  obtain ⟨k, C, p, build⟩ := NativePieceTable.exists_builder
  refine ⟨k, C, NativeOrdered.followedBy p NativePayloadLevel.code, ?_⟩
  intro K I S n j r out w base wb R guesses shapes A B T step N mem src bundles q m dst L
    idx demands fit alloc graph before widths bounded mass lanes stride big guessEnd shapeEnd
    shape resPos powPos span room budget words
  have baseLe : base ≤ dst := by dsimp [dst]; omega
  have dEnd : dst + m * 4 = dst + bundles * (4 * (3 * q)) := by dsimp [m]; ring
  have fitsDesc := room.of_le (show dst + bundles * (4 * (3 * q)) ≤ L.widths + m * 8 by
    rw [← dEnd]; exact Nat.le_add_right ..)
  obtain ⟨x, first, frame, ordered, pieces⟩ :=
    build T step N mem fit alloc graph before widths bounded mass lanes fitsDesc stride
      (big.of_le (by decide : 4 ≤ 80))
  let x' : Data 53 := ⟨regs S m L, x.mem⟩
  have args (j : Fin 11) : x'.regs (NativePayloadLevel.arg j) =
      NativePayloadLevel.arguments S m L j := by
    simp [x', regs, NativePayloadLevel.arg, j.isLt]
  have rows (t : Fin m) : let a := L.descriptors + t.val * 4
      x'.mem (a + 1) = idx.demand t .ab ∧ x'.mem (a + 3) = idx.demand t .cd ∧
        x'.mem (a + 2) = (arcNumber n _ _ (step.motifArc (step.motifAt t))).val := by
    obtain ⟨motif, rfl⟩ := step.motifAt.symm.surjective t
    obtain ⟨⟨b, i⟩, rfl⟩ := (relativeBundleOrder step.geometry).motifOrder.surjective motif
    have addr : dst + ((bundleNumber n j r b).val * (3 * q) + i.val) * 4 =
        dst + (bundleNumber n j r b).val * (4 * (3 * q)) + 4 * i.val := by ring
    simp only [demands, Equiv.apply_symm_apply, step.motifAt_index]
    change x.mem (dst + _ * 4 + 1) = _ ∧ x.mem (dst + _ * 4 + 3) = _ ∧
      x.mem (dst + _ * 4 + 2) = _
    rw [addr]
    obtain ⟨_, hab, cdArc, hcd⟩ := pieces b i
    exact ⟨hab, hcd, cdArc.trans (congrArg Fin.val (step.motifArc_ordinal b i))⟩
  have readWords (i : Fin m) (c : Fin 8) :
      x'.mem (L.guesses + i.val * 8 + c.val) = words i c := by
    apply frame
    have := i.isLt
    have := c.isLt
    change guesses + i.val * 8 + c.val < base
    omega
  have grid : NativeGridAdmission.Holds S.resolution
      (fun z => (S.shape z).bound) shapes x'.mem := by
    intro z
    apply (frame _ ?_).trans (shape z)
    have ab := (z .ab).isLt
    have cd := (z .cd).isLt
    have bound := Nat.mul_le_mul_right (S.resolution + 1) ab
    rw [Nat.succ_mul] at bound
    omega
  have oldBound (i : Fin m) (e) : idx.demand i e ≤ R := by
    rw [demands]
    exact (relativeBundleOrder step.geometry).demandAt_le _ (fun a => bounded _) _ e
  obtain ⟨wf, df, lf, rf⟩ := budget
  have scan := NativePayloadLevel.exec idx L x' args
    (fun t => ⟨(rows t).1, (rows t).2.1⟩) grid resPos powPos span
    (le_refl _) (guessEnd.trans (baseLe.trans (Nat.le_add_right ..)))
    (shapeEnd.trans (baseLe.trans (Nat.le_add_right ..))) room big
    (fun i c => (readWords i c).symm ▸ fit _) (NativePayloadLevel.rowFits_of_width_bound idx
      oldBound wf df lf rf)
  obtain ⟨y, second, yes, binary, vals, preserved⟩ := scan
  obtain ⟨z, run, regs, same⟩ := NativeOrdered.followedBy_exec_right first second
  have keep (a : ℕ) (ha : a < dst + m * 4) : z.mem a = x.mem a :=
    (congrFun same a).trans (preserved a (.inl ha))
  refine ⟨z, run, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regs NativePayloadLevel.result]
    simp only [readWords] at yes
    cases parsed : (PayloadCodec.ofIndex idx).read words with
    | none =>
      have no : y.regs NativePayloadLevel.result ≠ 1 := by
        rintro ok
        obtain ⟨child, eq⟩ := yes.mp ok
        have hit := (PayloadCodec.ofIndex_read_eq_some idx words child).mpr eq
        simp [parsed] at hit
      exact binary.resolve_right no
    | some child =>
      exact yes.mpr ⟨child, (PayloadCodec.ofIndex_read_eq_some idx words child).mp parsed⟩
  · intro i c
    exact (congrFun same _).trans (by simpa only [readWords] using vals i c)
  · intro t
    exact (keep _ (by have := t.isLt; omega)).trans (rows t).2.2
  · exact DemandImage.congr_prefix ⟨fun t => (rows t).1, fun t => (rows t).2.1⟩ keep
  · have values : NativePieceTable.PieceImage step N dst x.mem := by
      refine ⟨?_, ?_, fun b i => (pieces b i).1⟩
      · change src ≤ dst
        dsimp only [dst]
        omega
      · intro v k
        change x.mem (dst - src + (v.val * bundleStride j + k.val)) = _
        have tableEq : dst - src = base + 2 * src + bundles + 2 * src + src := by
          unfold dst
          omega
        rw [tableEq]
        exact ordered v k
    exact values.congr_prefix keep
  · intro a ha
    exact (keep a (ha.trans_le (baseLe.trans (Nat.le_add_right ..)))).trans (frame _ ha)

/-- One fixed machine constructs the graph descriptors, tests the guesses, writes all announced
widths and returns the acceptance bit in its last register bank. -/
theorem exists_builder : ∃ (k C : ℕ) (p : Code .exact ((NativeOrdered.Registers k + 23) + 53)),
    Builder k C p fun idx words result => result = 1 ↔ ∃ i, ∀ t, (idx.rows i t).val = words t := by
  obtain ⟨k, C, p, decide⟩ := exists_deciding_builder
  refine ⟨k, C, p, ?_⟩
  intro K I S n j r out w base wb R guesses shapes A B T step N mem src bundles q m dst L
    idx demands fit alloc graph before widths bounded mass lanes stride big guessEnd shapeEnd
    shape resPos powPos span room budget words
  obtain ⟨y, run, bit, vals, ids, demandImage, pieceImage, frame⟩ :=
    decide S T step N mem idx demands fit alloc graph before widths bounded mass lanes stride
      big guessEnd shapeEnd shape resPos powPos span room budget
  refine ⟨y, run, ?_, vals, ids, demandImage, pieceImage, frame⟩
  rw [bit]
  change ((PayloadCodec.ofIndex idx).read words).isSome.toNat = 1 ↔ _
  constructor
  · cases h : (PayloadCodec.ofIndex idx).read words with
    | none => simp
    | some child =>
      exact fun _ => ⟨child, (PayloadCodec.ofIndex_read_eq_some idx words child).mp h⟩
  · rintro ⟨child, eq⟩
    rw [(PayloadCodec.ofIndex_read_eq_some idx words child).mpr eq]
    rfl

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeGraphAdmission
