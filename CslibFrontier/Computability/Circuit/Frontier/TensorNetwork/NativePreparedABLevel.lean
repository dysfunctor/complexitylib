/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABBundle
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABBundle
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedABGatherRows
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePreparedCDRawLookup
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TerminalRecordGather
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native level-wide thick bundle producer

Scan both actual orientations of every ordered bundle. The fixed gather
kernels reuse one bank of scratch rows, so a thick word is concatenated
once per side and remains available to every motif slice.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedABLevel

open WordRAM Geometry SixPartyLayout NativeMotifInput PlacementTable

private abbrev worker : Fin 44 → Fin 98 := Fin.castAdd 54
private abbrev template : Fin 44 → Fin 98 := fun i => Fin.natAdd 44 (Fin.castAdd 10 i)
private abbrev cursor : Fin 98 := 88
private abbrev stop : Fin 98 := 89
private abbrev ordered : Fin 98 := 90
private abbrev rawBase : Fin 98 := 91
private abbrev stride : Fin 98 := 92
private abbrev bundleStrideReg : Fin 98 := 93
private abbrev one : Fin 98 := 94
private abbrev two : Fin 98 := 95
private abbrev tmp : Fin 98 := 96
private abbrev other : Fin 98 := 97

private abbrev inputBank : Fin 34 → Fin 44 := Fin.castAdd 10
private abbrev inReg : Fin 44 := inputBank NativePreparedABGatherRows.inputs
private abbrev dstReg : Fin 44 := inputBank NativePreparedABGatherRows.dest
private abbrev sideReg : Fin 44 := inputBank NativePreparedABGatherRows.orientation
private abbrev input : Fin 98 := worker inReg
private abbrev dest : Fin 98 := worker dstReg
private abbrev orientation : Fin 98 := worker sideReg

private def setup : Code .exact 98 := ram_exact[
  tmp ← cursor / two; tmp ← tmp * bundleStrideReg; input ← ordered + tmp;
  tmp ← cursor * stride; dest ← rawBase + tmp;
  other ← cursor % two; orientation ← one - other]

private def increment : Code .exact 98 := .op (.exactBin .add cursor cursor one)

private def visit : Code .exact 98 :=
  .seq (.seq (copyBank template worker tmp) setup)
    (.seq (abBundleCode.rename worker) increment)

/-- Fixed native concatenation of both thick concatenations for every actual bundle. -/
def code : Code .exact 98 := .loop (.lt cursor stop) visit

private def bundleInitialFor (flags : Option ℕ) (T : NativePreparedCDRawLookup.Arrays)
    (d h q ord rows dst : ℕ) (side : Bool) (mem : ℕ → ℕ) : Data 44 :=
  match flags with
  | none => abBundleInitial T d h q ord rows dst side mem
  | some base => (abBundleInitial T d h q ord rows dst side mem).set 33 base

private def initialFor (T : NativePreparedCDRawLookup.Arrays)
    (j r bundles ordered rows base cap : ℕ) (flags : Option ℕ) (mem : ℕ → ℕ) : Data 98 :=
  let blueprint := bundleInitialFor flags T (2 ^ j) (2 ^ shrinkBits j r) (quarter (2 ^ j))
    0 rows 0 true mem
  NativeOrdered.banks (NativeOrdered.banks blueprint blueprint.regs)
    ![0, 2 * bundles, ordered, base, cap, bundleStride j, 1, 2, 0, 0]

/-- The same row scratch is reused in every iteration. -/
def initial (T : NativePreparedCDRawLookup.Arrays) (j r bundles ordered rows base cap : ℕ)
    (mem : ℕ → ℕ) : Data 98 :=
  let blueprint := abBundleInitial T (2 ^ j) (2 ^ shrinkBits j r) (quarter (2 ^ j))
    0 rows 0 true mem
  NativeOrdered.banks (NativeOrdered.banks blueprint blueprint.regs)
    ![0, 2 * bundles, ordered, base, cap, bundleStride j, 1, 2, 0, 0]

/-- Start the level-wide active-only pass with the same two worker banks. -/
def selectedInitial (T : NativePreparedCDRawLookup.Arrays)
    (j r bundles ordered rows base cap flags : ℕ) (mem : ℕ → ℕ) : Data 98 :=
  initialFor T j r bundles ordered rows base cap (some flags) mem

private def Fixed (x : Data 98) (T : NativePreparedCDRawLookup.Arrays)
    (j r bundles ordered rows base cap : ℕ) (flags : Option ℕ := none) : Prop :=
  (∀ k : Fin 44, x.regs (template k) =
    (bundleInitialFor flags T (2 ^ j) (2 ^ shrinkBits j r) (quarter (2 ^ j))
      0 rows 0 true x.mem).regs k) ∧
  ∀ k : Fin 98, 89 ≤ k.val ∧ k.val ≤ 95 →
    x.regs k = (initialFor T j r bundles ordered rows base cap flags x.mem).regs k

private theorem worker_ne (i : Fin 44) (k : Fin 98) (hk : 44 ≤ k.val) : worker i ≠ k :=
  fun eq => i.isLt.not_ge ((congrArg Fin.val eq).symm ▸ hk)

-- Both setup and the gather preserve the template and the public register arguments.
private theorem Fixed.transfer {x y : Data 98} {T : NativePreparedCDRawLookup.Arrays}
    {j r bundles ord rows base cap : ℕ} {flags : Option ℕ}
    (fixed : Fixed x T j r bundles ord rows base cap flags)
    (same : ∀ k, 44 ≤ k.val → k.val < 96 → k ≠ cursor → y.regs k = x.regs k) :
    Fixed y T j r bundles ord rows base cap flags := by
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · have lo : 44 ≤ (template k).val := Nat.le_add_right ..
    have hi : (template k).val < 88 := Nat.add_lt_add_left k.isLt 44
    have ne : template k ≠ cursor := (show template k < cursor from hi).ne
    rw [same _ lo (by omega) ne, fixed.1]
    cases flags <;> rfl
  · have ne : k ≠ cursor := (show cursor < k from hk.1).ne'
    rw [same _ (by omega) (by omega) ne, fixed.2 k hk]
    cases flags <;> rfl

-- Reset the mutable registers from the public template and replace the three live arguments.
private theorem prepare_exec {w j r bundles ord rows base cap : ℕ} {flags : Option ℕ}
    (T : NativePreparedCDRawLookup.Arrays) (x : Data 98)
    (fixed : Fixed x T j r bundles ord rows base cap flags)
    (i : Fin (2 * bundles)) (idx : x.regs cursor = i.val)
    (orderFit : Fits w (ord + bundles * bundleStride j))
    (baseFit : Fits w (base + (2 * bundles) * cap)) (small : Fits w 2)
    (indexFit : Fits w (2 * bundles)) :
    let b := i.val / 2
    let outgoing := decide (i.val % 2 = 1)
    ∃ y, ExecWithin w (.seq (copyBank template worker tmp) setup) x y 52 ∧
      y.mem = x.mem ∧ y.regs cursor = i.val ∧ Fixed y T j r bundles ord rows base cap flags ∧
      y.comap worker = bundleInitialFor flags T (2 ^ j) (2 ^ shrinkBits j r) (quarter (2 ^ j))
        (ord + b * bundleStride j) rows (base + i.val * cap) outgoing x.mem := by
  intro b outgoing
  let blueprint := bundleInitialFor flags T (2 ^ j) (2 ^ shrinkBits j r) (quarter (2 ^ j))
    0 rows 0 true x.mem
  obtain ⟨q, copied, qm, workerAt, others⟩ := copyBank_exec (B := .exact) template worker tmp
    (Fin.castAdd_injective 44 54)
    (fun i j => (Fin.castAdd_ne_natAdd j (Fin.castAdd 10 i)).symm) w x
  have get (k : Fin 98) (hk : 89 ≤ k.val ∧ k.val ≤ 95 := by decide) := fixed.2 k hk
  have stable (k : Fin 98) (hk : 44 ≤ k.val) : q.regs k = x.regs k :=
    others k (fun l => worker_ne l k hk)
  have qIdx : q.regs cursor = i.val := (stable cursor (by decide)).trans idx
  have qOrd : q.regs ordered = ord := (stable ordered (by decide)).trans (get ordered)
  have qStride : q.regs stride = cap := (stable stride (by decide)).trans (get stride)
  have qBase : q.regs rawBase = base := (stable rawBase (by decide)).trans (get rawBase)
  have qMul : q.regs bundleStrideReg = bundleStride j :=
    (stable bundleStrideReg (by decide)).trans (get bundleStrideReg)
  have qOne : q.regs one = 1 := (stable one (by decide)).trans (get one)
  have qTwo : q.regs two = 2 := (stable two (by decide)).trans (get two)
  have bLt : b < bundles := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
    (by have := i.isLt; omega)
  have mulFit := Nat.mul_le_mul_right (bundleStride j) bLt.le
  have bFit : Fits w b := (indexFit.of_le i.isLt.le).of_le (Nat.div_le_self ..)
  have ordFit := orderFit.of_le (Nat.add_le_add_left mulFit _)
  have mulB : Fits w (b * bundleStride j) := ordFit.of_le (Nat.le_add_left ..)
  have mulI := Nat.mul_le_mul_right cap i.isLt.le
  have dstFit := baseFit.of_le (Nat.add_le_add_left mulI _)
  have mulR : Fits w (i.val * cap) := dstFit.of_le (Nat.le_add_left ..)
  have sm := small.of_le (Nat.mod_lt i.val (by decide : 0 < 2)).le
  have hSide : (!outgoing).toNat = 1 - i.val % 2 := by
    by_cases h : i.val % 2 = 1 <;> simp [outgoing, h]
    omega
  let y0 := (q.set tmp b).set tmp (b * bundleStride j)
  let y1 := (y0.set input (ord + b * bundleStride j)).set tmp (i.val * cap)
  let y2 := (y1.set dest (base + i.val * cap)).set other (i.val % 2)
  let y := y2.set orientation (!outgoing).toNat
  have subFit : Fits w (1 - i.val % 2) :=
    small.of_le ((Nat.sub_le ..).trans (by decide))
  have run : ExecWithin w setup q y 7 := by
    wram_exec [setup, qIdx, qOrd, qStride, qBase, qMul, qOne, qTwo, bFit, mulB, ordFit, mulR,
      dstFit, sm, subFit, y, y2, y1, y0, b]
    rw [← hSide]
  have keep (k : Fin 98) (hk : 44 ≤ k.val ∧ k.val < 96) : y.regs k = q.regs k :=
    run.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => 44 ≤ k.val ∧ k.val < 96) (by decide) k hk)
  have memY : y.mem = x.mem := qm
  have stays : Fixed y T j r bundles ord rows base cap flags :=
    fixed.transfer fun k lo hi _ => (keep k ⟨lo, hi⟩).trans (stable k lo)
  have qView : q.comap worker = blueprint := by
    apply Data.ext
    · funext k
      exact (workerAt k).trans (fixed.1 k)
    · cases flags <;> exact qm
  have yView : y.comap worker =
      bundleInitialFor flags T (2 ^ j) (2 ^ shrinkBits j r) (quarter (2 ^ j))
        (ord + b * bundleStride j) rows (base + i.val * cap) outgoing x.mem := by
    have inj : Function.Injective worker := Fin.castAdd_injective 44 54
    have setView : y.comap worker =
        (((q.comap worker).set inReg (ord + b * bundleStride j)).set dstReg
          (base + i.val * cap)).set sideReg (!outgoing).toNat := by
      have htmp (k : Fin 44) : worker k ≠ tmp := worker_ne k tmp (by decide)
      have hot (k : Fin 44) : worker k ≠ other := worker_ne k other (by decide)
      unfold y y2 y1 y0 input dest orientation
      rw [Data.comap_set inj, Data.comap_set_of_forall_ne _ _ _ hot, Data.comap_set inj,
        Data.comap_set_of_forall_ne _ _ _ htmp, Data.comap_set inj,
        Data.comap_set_of_forall_ne _ _ _ htmp, Data.comap_set_of_forall_ne _ _ _ htmp]
    rw [setView, qView]
    apply Data.ext
    · funext k
      cases flags <;> fin_cases k <;> rfl
    · cases flags <;> rfl
  exact ⟨y, copied.seq run, memY, (keep _ (by decide)).trans qIdx, stays, yView⟩

variable {K : Type} {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)

local notation "D" => 2 ^ j
local notation "H" => 2 ^ shrinkBits j r
local notation "Q" => quarter D
local notation "Bundles" => bundleCount n j r
local notation "OldArc" => Arc n (2 ^ j) (shrinkBits j r)
local notation "OldCount" => (n * H * (D + D))

private def rank (b : Fin Bundles) (outgoing : Bool) : ℕ :=
  2 * b.val + outgoing.toNat

private theorem rank_injective (b c : Fin Bundles) (outgoing next : Bool)
    (h : rank b outgoing = rank c next) : b = c ∧ outgoing = next := by
  have sa := outgoing.toNat_lt
  have sb := next.toNat_lt
  unfold rank at h
  have same : b.val = c.val := by omega
  refine ⟨Fin.ext same, ?_⟩
  rw [same, Nat.add_right_inj] at h
  cases outgoing <;> cases next <;> simp at h ⊢

/-- The actual physical world before the reusable gather scratch. -/
structure Before (T : NativePreparedCDRawLookup.Arrays) (n j r ord rows : ℕ) : Prop where
  ordered : ord + bundleCount n j r * bundleStride j ≤ rows
  routes : T.routes + n * 2 ^ j * 2 ^ shrinkBits j r ≤ rows
  widths : T.widths + n * 2 ^ j * 2 ^ shrinkBits j r ≤ rows
  hidden : T.hidden + n * 2 ^ shrinkBits j r * (2 ^ j + 2 ^ j) ≤ rows

-- Frame all old reads and each previously completed bundle across the reused scratch.
/-- Compute the actual entire two-sided level-wide A/B raw bundle tape. -/
theorem exec {w ord rows base cap : ℕ} (T : NativePreparedCDRawLookup.Arrays)
    (words : (a : OldArc) → Bool → BitString (N.width a)) (mem : ℕ → ℕ)
    (before : Before T n j r ord rows) (rowsBefore : rows + 3 * Q ≤ base)
    (room : Fits w (base + (2 * Bundles) * cap)) (small : Fits w 2)
    (indexFit : Fits w (2 * Bundles))
    (extent : ∀ b : Fin Bundles, (step.abBundleTape N b).extent ≤ cap)
    (orderedAt : ∀ (b : Fin Bundles) (k : Fin (bundleStride j)),
      mem (ord + (b.val * bundleStride j + k.val)) = Fin.val (Subtype.val (step.orderedAt b k)))
    (routes : ∀ a, mem (T.routes + (arcNumber n D (shrinkBits j r) a).val) =
      (arcNumber n D (shrinkBits j r) (A.route a)).val)
    (widths : ∀ a, mem (T.widths + (arcNumber n D (shrinkBits j r) a).val) = N.width a)
    (reads : ∀ (a : OldArc) (outgoing : Bool) (i : Fin (N.width a)),
      mem (NativePreparedABGatherRows.rawPointer (A := A) T (!outgoing) mem a + i.val) =
        (words a outgoing i).toNat)
    (rawBefore : ∀ (a : OldArc) (outgoing : Bool),
      NativePreparedABGatherRows.rawPointer (A := A) T (!outgoing) mem a + N.width a ≤ rows) :
    ∃ y, ExecWithin w code (initial T j r Bundles ord rows base cap mem) y
        ((7 * cap + 62 * Q + 59) * (2 * Bundles) + 2) ∧
      step.RawABBundleImage N words base cap y.mem ∧
      ∀ a, (a < rows ∨ rows + 3 * Q ≤ a) →
        (a < base ∨ base + (2 * Bundles) * cap ≤ a) → y.mem a = mem a := by
  let x := initial T j r Bundles ord rows base cap mem
  let total := 2 * Bundles
  let maxStep := 7 * cap + 62 * Q + 57
  let atBundle (z : Data 98) (b : Fin Bundles) (bSide : Bool) :=
    ∀ i : Fin (step.abBundleTape N b).extent,
      z.mem (abBundleBase (n := n) (j := j) (r := r) base cap b bSide + i.val) =
        ((step.abBundleTape N b).pack (fun k => words (step.abBundleArc b k) bSide) i).toNat
  let I (k : ℕ) (z : Data 98) : Prop :=
    Fixed z T j r Bundles ord rows base cap ∧
    (∀ (b : Fin Bundles) (outgoing : Bool), rank b outgoing < k →
      atBundle z b outgoing) ∧
    ∀ a, (a < rows ∨ rows + 3 * Q ≤ a) →
      (a < base ∨ base + total * cap ≤ a) → z.mem a = mem a
  have started : I 0 x := by
    refine ⟨⟨fun k => ?_, fun _ _ => rfl⟩, ?_, fun _ _ _ => rfl⟩
    · have loc : template k = Fin.castAdd 10 (Fin.natAdd 44 k) := Fin.ext rfl
      rw [loc]
      let t := abBundleInitial T D H Q 0 rows 0 true mem
      change Fin.append (Fin.append t.regs t.regs)
        (![0, 2 * Bundles, ord, base, cap, bundleStride j, 1, 2, 0, 0] : Fin 10 → ℕ)
        (Fin.castAdd 10 (Fin.natAdd 44 k)) = t.regs k
      rw [Fin.append_left, Fin.append_right]
    · exact fun _ _ h => (Nat.not_lt_zero _ h).elim
  have advance (z : Data 98) (ok : I (z.regs cursor) z) (go : z.regs cursor < total) :
      ∃ y, ExecWithin w visit z y maxStep ∧ I (z.regs cursor + 1) y ∧
        y.regs cursor = z.regs cursor + 1 := by
    obtain ⟨fixed, past, frame⟩ := ok
    let i : Fin total := ⟨z.regs cursor, go⟩
    have bLt : i.val / 2 < Bundles := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).2
      (by have := i.isLt; unfold total at *; omega)
    let b : Fin Bundles := ⟨i.val / 2, bLt⟩
    let outgoing := decide (i.val % 2 = 1)
    have idx : rank b outgoing = i.val := by
      have toNat : outgoing.toNat = i.val % 2 := by
        by_cases h : i.val % 2 = 1 <;> simp [outgoing, h]
        omega
      change 2 * (i.val / 2) + outgoing.toNat = i.val
      rw [toNat]
      omega
    let dst := base + i.val * cap
    have baseEq : abBundleBase (n := n) (j := j) (r := r) base cap b outgoing = dst := by
      change base + rank b outgoing * cap = _
      rw [idx]
    have dstBefore : rows + 3 * Q ≤ dst := rowsBefore.trans (Nat.le_add_right ..)
    have low (a : ℕ) (ha : a < rows) : z.mem a = mem a :=
      frame a (.inl ha) (.inl (ha.trans_le (rowsBefore.trans' (Nat.le_add_right ..))))
    have stores (k : Fin (bundleStride j)) :
        z.mem (ord + (b.val * bundleStride j + k.val)) =
          Fin.val (Subtype.val (step.orderedAt b k)) := by
      have hi := Nat.mul_le_mul_right (bundleStride j) b.isLt
      rw [Nat.succ_mul] at hi
      exact (low _ (by have := before.ordered; have := k.isLt; omega)).trans (orderedAt b k)
    have routes' (a : OldArc) : z.mem (T.routes + (arcNumber n D (shrinkBits j r) a).val) =
        (arcNumber n D (shrinkBits j r) (A.route a)).val :=
      (low _ ((Nat.add_lt_add_left (arcNumber n D (shrinkBits j r) a).isLt _).trans_le
        before.routes)).trans (routes a)
    have widths' (a : OldArc) : z.mem (T.widths + (arcNumber n D (shrinkBits j r) a).val) =
        N.width a :=
      (low _ ((Nat.add_lt_add_left (arcNumber n D (shrinkBits j r) a).isLt _).trans_le
        before.widths)).trans (widths a)
    have reads' (k : Fin Q) (bit : Fin (N.width (step.abBundleArc b k))) :
        z.mem (NativePreparedABGatherRows.rawPointer (A := A) T (!outgoing) z.mem
          (step.abBundleArc b k) + bit.val) =
            (words (step.abBundleArc b k) outgoing bit).toNat :=
      (NativePreparedABGatherRows.rawBit_of_prefix before.hidden low
        (rawBefore (step.abBundleArc b k) outgoing) bit).trans (reads _ outgoing bit)
    have dstLe : dst + (step.abBundleTape N b).extent ≤ base + total * cap :=
      baseEq ▸ abBundleBase_end_le base b outgoing (extent b)
    have pieceFit := room.of_le dstLe
    have listBound : ord + b.val * bundleStride j + Q ≤ rows := by
      have capRows := before.ordered
      have bEnd := Nat.mul_le_mul_right (bundleStride j) b.isLt
      rw [Nat.succ_mul] at bEnd
      have widthBound : Q ≤ bundleStride j := by unfold bundleStride; omega
      omega
    have ordFit := room.of_le (before.ordered.trans (show rows ≤ base + total * cap by omega))
    obtain ⟨configured, prepared, _, sameIndex, fixed', initialView⟩ :=
      prepare_exec T z fixed i rfl ordFit room small indexFit
    obtain ⟨g, gather, recorded, localFrame⟩ := step.abBundle_exec N T b outgoing words z.mem
      stores routes' widths' reads' listBound before.routes before.widths before.hidden
      (fun k => by
        rw [NativePreparedABGatherRows.rawPointer_of_prefix before.hidden low]
        exact rawBefore _ outgoing)
      dstBefore (small.of_le (by decide)) pieceFit
    have exactInit : configured.comap worker =
        abBundleInitial T D H Q (ord + b.val * bundleStride j) rows dst outgoing z.mem :=
      initialView
    let joined := g.extend worker configured
    have workerRun : ExecWithin w (abBundleCode.rename worker) configured joined
        (7 * (step.abBundleTape N b).extent + 62 * Q + 4) :=
      (exactInit.symm ▸ gather).rename (Fin.castAdd_injective 44 54)
    have sameMem : joined.mem = g.mem := rfl
    have joinedKeep (k : Fin 98) (hk : 44 ≤ k.val) : joined.regs k = configured.regs k :=
      Data.extend_regs_of_forall_ne g configured k (fun l => worker_ne l k hk)
    have cAt : joined.regs cursor = i.val := (joinedKeep cursor (by decide)).trans sameIndex
    have oneAt : joined.regs one = 1 :=
      (joinedKeep one (by decide)).trans (fixed'.2 one (by decide))
    let y := joined.set cursor (i.val + 1)
    have inc : ExecWithin w increment joined y 1 := by
      have h := indexFit.of_le i.isLt
      wram_exec [increment, cAt, oneAt, h, y]
    have stay k (hk : k ≠ cursor) : y.regs k = joined.regs k := Function.update_of_ne hk _ _
    have fixedY : Fixed y T j r Bundles ord rows base cap :=
      fixed'.transfer fun k lo _ ne => (stay k ne).trans (joinedKeep k lo)
    have noChange (a : ℕ) (hr : a < rows ∨ rows + 3 * Q ≤ a)
        (hd : a < dst ∨ dst + (step.abBundleTape N b).extent ≤ a) :
        y.mem a = z.mem a := localFrame a hr hd
    have finalStep : ExecWithin w visit z y maxStep := by
      unfold visit
      refine (prepared.seq (workerRun.seq inc)).mono ?_
      have := extent b
      unfold maxStep
      omega
    refine ⟨y, finalStep, ⟨fixedY, ?_, ?_⟩, rfl⟩
    · intro p s prior bit
      let addr := abBundleBase (n := n) (j := j) (r := r) base cap p s + bit.val
      by_cases now : rank p s = i.val
      · have id := rank_injective p b s outgoing (now.trans idx.symm)
        obtain ⟨rfl, rfl⟩ := id
        rw [baseEq]
        exact recorded bit
      have pastRank : rank p s < i.val :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ prior) now
      have left : addr < dst := by
        have ib := bit.isLt.trans_le (extent p)
        have beforeSlot := Nat.mul_le_mul_right cap pastRank
        rw [Nat.succ_mul] at beforeSlot
        change base + rank p s * cap + bit.val < base + i.val * cap
        omega
      have row : rows + 3 * Q ≤ addr := by
        change _ ≤ base + rank p s * cap + bit.val
        omega
      exact (noChange addr (.inr row) (.inl left)).trans (past p s pastRank bit)
    · intro a scratchGap outputGap
      have hereGap : a < dst ∨ dst + (step.abBundleTape N b).extent ≤ a :=
        outputGap.imp (fun h => h.trans_le (Nat.le_add_right ..)) (dstLe.trans ·)
      exact (noChange a scratchGap hereGap).trans (frame a scratchGap outputGap)
  obtain ⟨y, run, ⟨_, packed, frame⟩, _⟩ := ExecWithin.loop_count
    (index := cursor) (limit := stop) (N := total) (x := x) I
    (fun _ h => h.1.2 stop (by decide)) advance (Nat.zero_le _) started
  refine ⟨y, ?_, ?_, frame⟩
  · change ExecWithin w (.loop (.lt cursor stop) visit) x y _
    simpa only [show x.regs cursor = 0 from rfl, Nat.sub_zero, Nat.mul_comm total] using run
  · exact fun b s => packed b s (abBundleRank_lt b s)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep.NativePreparedABLevel
