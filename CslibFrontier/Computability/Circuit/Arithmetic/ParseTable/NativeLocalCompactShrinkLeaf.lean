/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/
-- upstream: candidate
module

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalCompactBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalDecodeLeaves
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedABSource

/-!
# Compact Shrinking Leaf Emitter

This module compiles a single shrinking leaf (`ShrinkVertexStep.shrinkData`) into a
`CompactOp.shrink` plus register instructions in a `CompactHead` program, proving prefix
preservation, exact register count, uniform `(M, L, B)` bounds, and exact materialization
soundness under `numberedCatalog label T` and `laneOrders canonicalOrders`.
-/

@[expose] public section

open Cslib.ForMathlib.Fin (balancedBlockSize)

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Cslib.Circuits.Frontier
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Geometry SixPartyLayout NativeShrinkLookupBatch BlockTables WordRAM PlacementTable
  PlacementTable.NativeBlock

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B)

/-! ### Pure geometric helpers (network-free) -/

/-- The input arc corresponding to half-wire `i` of fiber owner `o` at output position `v`. -/
def ownerHalfArc (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    {oc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
    (o : Fin oc) (i : Fin (2 ^ j + 2 ^ j)) : Arc n (2 ^ j) (shrinkBits j r) :=
  let u := (step.ownerAt v owners o).val
  let d := match finSumFinEquiv.symm i with
    | .inl s => incidentDart u s
    | .inr s => step.geometry.move.symm (incidentDart u s)
  step.inputNumbering.edges.symm d

theorem width_ownerHalfArc {K : Type} [Field K] (N : A.Network K)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    {oc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
    (o : Fin oc) (i : Fin (2 ^ j + 2 ^ j)) :
    N.width (step.ownerHalfArc v owners o i) = step.halfWidth N v owners o i := by
  unfold ownerHalfArc halfWidth Geometry.slotWidth
  cases finSumFinEquiv.symm i <;> rfl

theorem haloDart_ownerHalfArc (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    {oc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
    (o : Fin oc) (i : Fin (2 ^ j + 2 ^ j)) :
    step.HaloDart (relativeBundleOrder step.geometry) v
      (step.inputNumbering.edges (step.ownerHalfArc v owners o i)) := by
  unfold ownerHalfArc
  rw [Equiv.apply_symm_apply]
  have hrel : step.geometry.relocate step.layout (step.ownerAt v owners o).val =
      step.outputNumbering.nodes.symm v := (step.ownerAt v owners o).property
  cases finSumFinEquiv.symm i with
  | inl s =>
    refine Or.inl (Or.inl ?_)
    rw [← Geometry.relocate_oldPosition]
    exact hrel
  | inr s =>
    refine Or.inl (Or.inr ?_)
    rw [Equiv.apply_symm_apply, ← Geometry.relocate_oldPosition]
    exact hrel

/-- Network-free version of `step.abHalfKey`, using `relativeBundleOrder step.geometry`. -/
def canonicalAbHalfKey (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (outgoing : Bool) (partyEq : m.party = abParty outgoing)
    (i : Fin (quarter (2 ^ j))) : step.Records v :=
  step.orientedHalfKey v
    ((relativeBundleOrder step.geometry).abDart m.motif outgoing i) (!outgoing) (by
      rw [(relativeBundleOrder step.geometry).abDart_owner, ← partyEq, m.roleSite_eq])

theorem canonicalAbHalfKey_eq {K : Type} [Field K] (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (m : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v))
    (outgoing : Bool) (partyEq : m.party = abParty outgoing)
    (i : Fin (quarter (2 ^ j))) :
    step.canonicalAbHalfKey v m outgoing partyEq i =
      step.abHalfKey v N term m outgoing partyEq i := by
  unfold canonicalAbHalfKey abHalfKey
  congr 1
  rw [horder]

/-- Index of a supply wire in `Fin 8`, matching `allSupplies`. -/
def supplyFin : Supply → Fin 8
  | .ac => ⟨0, by omega⟩
  | .am => ⟨1, by omega⟩
  | .cm => ⟨2, by omega⟩
  | .dn => ⟨3, by omega⟩
  | .bc => ⟨4, by omega⟩
  | .bn => ⟨5, by omega⟩
  | .cn => ⟨6, by omega⟩
  | .dm => ⟨7, by omega⟩

/-- Supply wire at index `k : Fin 8`, matching `allSupplies`. -/
def finSupply (k : Fin 8) : Supply :=
  allSupplies.getD k.val .ac

theorem finSupply_supplyFin (e : Supply) : finSupply (supplyFin e) = e := by
  cases e <;> rfl

theorem partyIdx_le (p : Party) : partyIdx p ≤ 5 := by
  cases p <;> decide

/-! ### Reusable batch emitter for motif `(abTot, demAb, copies)` -/

/-- Batch of `(abTot, demAb, copies)` registers for `c` motifs. -/
structure MotifBatchRegs (c : ℕ) where
  abTot : Fin c → ℕ
  demAb : Fin c → ℕ
  cop : Fin c → ℕ
  prog : List CompactReg

section MotifBatch

variable (res power : ℕ) {c : ℕ} (motif : Fin c → step.geometry.Motif)
  (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (prog : List CompactReg)

/-- Emit `abTot`, `demAb`, and `copies` for a family of `c` motifs in `3 * c` registers. -/
def emitMotifBatch : MotifBatchRegs c :=
  let r1 := emitFinRegs (fun i : Fin c =>
    .sum (List.ofFn fun k : Fin (quarter (2 ^ j)) => inReg (step.motifAbArc (motif i) k))) prog
  let r2 := emitFinRegs (fun i : Fin c =>
    .balanced (r1.1 i) (3 * quarter (2 ^ j))
      ((relativeBundleOrder step.geometry).motifOrder.symm (motif i)).2.val) r1.2
  let r3 := emitFinRegs (fun i : Fin c =>
    .gridCopies [r2.1 i, inReg (step.motifCdArc (motif i))] (power * res)) r2.2
  ⟨r1.1, r2.1, r3.1, r3.2⟩

theorem emitMotifBatch_prefix :
    prog <+: (step.emitMotifBatch res power motif inReg prog).prog :=
  ((emitFinRegs_prefix ..).trans (emitFinRegs_prefix ..)).trans (emitFinRegs_prefix ..)

theorem emitMotifBatch_length :
    (step.emitMotifBatch res power motif inReg prog).prog.length = prog.length + 3 * c := by
  unfold emitMotifBatch; simp only [emitFinRegs_length]; ring

theorem emitMotifBatch_bounded {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits) (hin : ∀ a, inReg a ≤ M)
    (hL : max (quarter (2 ^ j)) 2 ≤ L)
    (hM : max (prog.length + 3 * c) (max (3 * quarter (2 ^ j)) (power * res)) ≤ M) :
    let b := step.emitMotifBatch res power motif inReg prog
    (∀ g ∈ b.prog, g.Bounded M L B_bits) ∧
    (∀ i, b.abTot i ≤ M) ∧ (∀ i, b.demAb i ≤ M) ∧ (∀ i, b.cop i ≤ M) := by
  unfold emitMotifBatch; extract_lets r1 r2 r3
  have hl3 : r3.2.length ≤ M :=
    (step.emitMotifBatch_length res power motif inReg prog).trans_le (le_of_max_le_left hM)
  obtain ⟨hl2, h3_le⟩ := emitFinRegs_le_of_length_le hl3
  obtain ⟨hl1, h2_le⟩ := emitFinRegs_le_of_length_le hl2
  obtain ⟨-, h1_le⟩ := emitFinRegs_le_of_length_le hl1
  simp only [max_le_iff] at hL hM
  obtain ⟨_, hq, hpr⟩ := hM
  have hp1 : ∀ g ∈ r1.2, g.Bounded M L B_bits :=
    emitFinRegs_bounded _ _ hp fun _ => .sum_ofFn hL.1 fun _ => hin _
  have hp2 : ∀ g ∈ r2.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp1 fun i =>
    ⟨h1_le i, hq,
      ((relativeBundleOrder step.geometry).motifOrder.symm (motif i)).2.isLt.le.trans hq⟩
  have hp3 : ∀ g ∈ r3.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp2 fun i =>
    ⟨by simpa using hL.2, by simpa [hin] using h2_le i, hpr⟩
  exact ⟨hp3, h1_le, h2_le, h3_le⟩

end MotifBatch

theorem emitMotifBatch_sound {K : Type} [Field K] (S : ShrinkGrid K) (N : A.Network K)
    {c : ℕ} (motif : Fin c → step.geometry.Motif)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    {bound Wmax : ℕ} {halo : List Bool} {prog prog' : List CompactReg}
    (hpref : (step.emitMotifBatch S.resolution S.power motif inReg prog).prog <+: prog')
    (hinAb : ∀ i k, inReg (step.motifAbArc (motif i) k) < prog.length ∧
      (runCompactRegs bound halo prog).getD (inReg (step.motifAbArc (motif i) k)) 0 =
        N.width (step.motifAbArc (motif i) k) ∧ N.width (step.motifAbArc (motif i) k) ≤ Wmax)
    (hinCd : ∀ i, inReg (step.motifCdArc (motif i)) < prog.length ∧
      (runCompactRegs bound halo prog).getD (inReg (step.motifCdArc (motif i))) 0 =
        N.width (step.motifCdArc (motif i)) ∧ N.width (step.motifCdArc (motif i)) ≤ Wmax)
    (hbd : quarter (2 ^ j) * Wmax + Wmax + 1 ≤ bound) :
    let b := step.emitMotifBatch S.resolution S.power motif inReg prog
    let regs' := runCompactRegs bound halo prog'
    (∀ i, b.abTot i < b.prog.length ∧
      regs'.getD (b.abTot i) 0 =
        ∑ k : Fin (quarter (2 ^ j)), N.width (step.motifAbArc (motif i) k)) ∧
    (∀ i, b.demAb i < b.prog.length ∧
      regs'.getD (b.demAb i) 0 =
        (relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width (motif i) .ab) ∧
    (∀ i, b.cop i < b.prog.length ∧
      regs'.getD (b.cop i) 0 =
        gridCopies ((relativeBundleOrder step.geometry).demandAt
          (step.inputNetwork N).width (motif i)) S.resolution S.power) := by
  have hsize (i) := step.motifBounds S N (motif i) (fun k => (hinAb i k).2.2) (hinCd i).2.2
  have htotal : quarter (2 ^ j) * Wmax ≤ bound := by omega
  unfold emitMotifBatch at hpref ⊢
  extract_lets r1 r2 r3 at hpref
  have hr1 (i) : RegHolds bound halo r1.2 (r1.1 i)
      (∑ k : Fin (quarter (2 ^ j)), N.width (step.motifAbArc (motif i) k)) :=
    RegHolds.emitFinRegs_sum_ofFn (fun i k => ⟨(hinAb i k).1, (hinAb i k).2.1⟩)
      (fun i => (hsize i).total.trans htotal) i
  have hr2 (i) : RegHolds bound halo r2.2 (r2.1 i)
      ((relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width (motif i) .ab) :=
    RegHolds.emitFinRegs_balanced hr1 (fun i => (hsize i).ab.trans htotal) i
  have hr3 (i) : RegHolds bound halo r3.2 (r3.1 i)
      (gridCopies ((relativeBundleOrder step.geometry).demandAt
        (step.inputNetwork N).width (motif i)) S.resolution S.power) :=
    RegHolds.emitFinRegs_gridCopies_pair hr2
      (fun i => RegHolds.mono ((emitFinRegs_prefix ..).trans (emitFinRegs_prefix ..))
        ⟨(hinCd i).1, (hinCd i).2.1⟩)
      (fun i => (hsize i).copies.trans hbd) i
  have h13 (i) : RegHolds bound halo r3.2 (r1.1 i) _ :=
    (hr1 i).mono ((emitFinRegs_prefix ..).trans (emitFinRegs_prefix ..))
  have h23 (i) : RegHolds bound halo r3.2 (r2.1 i) _ := (hr2 i).mono (emitFinRegs_prefix ..)
  exact ⟨fun i => ⟨(h13 i).1, (h13 i).getD hpref⟩,
    fun i => ⟨(h23 i).1, (h23 i).getD hpref⟩,
    fun i => ⟨(hr3 i).1, (hr3 i).getD hpref⟩⟩

/-! ### Part 1: Fiber hidden-wire registers -/

/-- Fiber hidden-wire register bundle for a shrinking leaf. -/
structure ShrinkFiberRegs (oc d : ℕ) where
  ownerW : Fin oc → ℕ
  fiberW : ℕ
  halfOff : Fin (oc * (d + d)) → ℕ
  zeroR : ℕ
  prog : List CompactReg

def shrinkFiberRegCount (oc j : ℕ) : ℕ :=
  oc + 1 + oc * (2 ^ j + 2 ^ j) + 1

section FiberRegs

variable (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  {oc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
  (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (prog : List CompactReg)

/-- Emit `ownerW`, `fiberW`, `halfOff`, and `zeroR` for the fiber at `v`. -/
def emitShrinkFiberRegs : ShrinkFiberRegs oc (2 ^ j) :=
  let r1 := emitFinRegs (fun o : Fin oc =>
    .sum (List.ofFn fun i : Fin (2 ^ j + 2 ^ j) => inReg (step.ownerHalfArc v owners o i))) prog
  let r2 := emitReg r1.2 (.sum (List.ofFn r1.1))
  let r3 := emitFinRegs (fun oi : Fin (oc * (2 ^ j + 2 ^ j)) =>
    let p := finProdFinEquiv.symm oi
    .sum ((List.ofFn fun o' : Fin p.1.val => r1.1 (Fin.castLE p.1.isLt.le o')) ++
      List.ofFn fun i' : Fin p.2.val =>
        inReg (step.ownerHalfArc v owners p.1 (Fin.castLE p.2.isLt.le i')))) r2.2
  let r0 := emitReg r3.2 (.const 0)
  ⟨r1.1, r2.1, r3.1, r0.1, r0.2⟩

theorem emitShrinkFiberRegs_prefix :
    prog <+: (step.emitShrinkFiberRegs v owners inReg prog).prog :=
  (((emitFinRegs_prefix ..).trans (emitReg_prefix ..)).trans
    (emitFinRegs_prefix ..)).trans (emitReg_prefix ..)

theorem emitShrinkFiberRegs_length :
    (step.emitShrinkFiberRegs v owners inReg prog).prog.length =
      prog.length + shrinkFiberRegCount oc j := by
  unfold emitShrinkFiberRegs shrinkFiberRegCount
  simp only [emitFinRegs_length, emitReg, List.length_append, List.length_singleton]; ring

theorem emitShrinkFiberRegs_bounded {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits) (hin : ∀ a, inReg a ≤ M)
    (hL : oc + (2 ^ j + 2 ^ j) ≤ L) (hM : prog.length + shrinkFiberRegCount oc j ≤ M) :
    let fib := step.emitShrinkFiberRegs v owners inReg prog
    (∀ g ∈ fib.prog, g.Bounded M L B_bits) ∧
    fib.fiberW ≤ M ∧ (∀ oi, fib.halfOff oi ≤ M) ∧ fib.zeroR ≤ M := by
  unfold emitShrinkFiberRegs; extract_lets r1 r2 r3 r0
  have hl0 : r0.2.length ≤ M :=
    (step.emitShrinkFiberRegs_length v owners inReg prog).trans_le hM
  have h0_le : r3.2.length ≤ M := (emitReg_prefix ..).length_le.trans hl0
  obtain ⟨hl2, h3_le⟩ := emitFinRegs_le_of_length_le h0_le
  have h2_le : r1.2.length ≤ M := (emitReg_prefix ..).length_le.trans hl2
  obtain ⟨-, h1_le⟩ := emitFinRegs_le_of_length_le h2_le
  have hp1 : ∀ g ∈ r1.2, g.Bounded M L B_bits :=
    emitFinRegs_bounded _ _ hp fun _ => .sum_ofFn (by omega) fun _ => hin _
  have hp2 : ∀ g ∈ r2.2, g.Bounded M L B_bits :=
    emitReg_bounded hp1 (.sum_ofFn ((Nat.le_add_right oc _).trans hL) h1_le)
  have hp3 : ∀ g ∈ r3.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp2 fun oi =>
    ⟨by
      have := (finProdFinEquiv.symm oi).1.isLt; have := (finProdFinEquiv.symm oi).2.isLt
      simp only [List.length_append, List.length_ofFn]; omega,
    List.forall_mem_append.mpr ⟨List.forall_mem_ofFn_iff.mpr fun _ => h1_le _,
      List.forall_mem_ofFn_iff.mpr fun _ => hin _⟩⟩
  exact ⟨emitReg_bounded hp3 (Nat.zero_le _), h2_le, h3_le, h0_le⟩

end FiberRegs

-- Sum the two banks of half-wires first for one owner and then over the whole fiber.
private theorem fiberWidth_bounds {K : Type} [Field K] (N : A.Network K)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    {oc W : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
    (hw : ∀ o i, N.width (step.ownerHalfArc v owners o i) ≤ W) :
    (∀ o, step.ownerWidth N v owners o ≤ (2 ^ j + 2 ^ j) * W) ∧
    step.fiberWidth N v owners ≤ oc * ((2 ^ j + 2 ^ j) * W) := by
  have owner (o) : step.ownerWidth N v owners o ≤ (2 ^ j + 2 ^ j) * W := by
    simpa [ownerWidth, step.width_ownerHalfArc] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hw o i)
  exact ⟨owner, by simpa [fiberWidth] using
    Finset.sum_le_sum (s := Finset.univ) (fun o _ => owner o)⟩

theorem emitShrinkFiberRegs_sound {K : Type} [Field K] (N : A.Network K)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    {oc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    {bound Wmax : ℕ} {halo : List Bool} {prog prog' : List CompactReg}
    (hpref : (step.emitShrinkFiberRegs v owners inReg prog).prog <+: prog')
    (hin : ∀ o i, inReg (step.ownerHalfArc v owners o i) < prog.length ∧
      (runCompactRegs bound halo prog).getD (inReg (step.ownerHalfArc v owners o i)) 0 =
        N.width (step.ownerHalfArc v owners o i) ∧
      N.width (step.ownerHalfArc v owners o i) ≤ Wmax)
    (hbd : oc * ((2 ^ j + 2 ^ j) * Wmax) ≤ bound) :
    let fib := step.emitShrinkFiberRegs v owners inReg prog
    let regs' := runCompactRegs bound halo prog'
    fib.fiberW < fib.prog.length ∧
    regs'.getD fib.fiberW 0 = step.fiberWidth N v owners ∧
    fib.zeroR < fib.prog.length ∧
    regs'.getD fib.zeroR 0 = 0 ∧
    regVal bound regs' fib.zeroR = 0 ∧
    (∀ o i, regVal bound regs' (fib.halfOff (finProdFinEquiv (o, i))) =
      step.halfOffset N v owners o i) := by
  obtain ⟨hownLe, hfib⟩ := step.fiberWidth_bounds N v owners (fun o i => (hin o i).2.2)
  have hfibLe := hfib.trans hbd
  unfold emitShrinkFiberRegs at hpref ⊢
  extract_lets r1 r2 r3 r0 at hpref
  have hr1 (o) : RegHolds bound halo r1.2 (r1.1 o) (step.ownerWidth N v owners o) :=
    RegHolds.emitFinRegs_sum_ofFn
      (fun o i => ⟨(hin o i).1, (hin o i).2.1.trans (step.width_ownerHalfArc ..)⟩)
      (fun o => (hownLe o).trans ((Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt o.isLt)).trans hbd))
      o
  have hr2 : RegHolds bound halo r2.2 r2.1 (step.fiberWidth N v owners) :=
    RegHolds.emitReg_sum_ofFn hr1 hfibLe
  have hr3 : ∀ oi, RegHolds bound halo r3.2 (r3.1 oi)
      (step.halfOffset N v owners (finProdFinEquiv.symm oi).1 (finProdFinEquiv.symm oi).2) :=
    RegHolds.of_emitFinRegs _ _ (fun oi _ hrs => by
      simp only [CompactReg.evalRaw, List.map_append, List.sum_append, List.map_ofFn,
        List.sum_ofFn, Function.comp_apply, halfOffset, Packing.offset_id_eq_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun o' _ =>
        let h := hr1 _; getD_of_prefix_agreement hrs (emitReg_prefix ..) h.1 h.2)
        (Finset.sum_congr rfl fun i' _ => by
          have h := hin (finProdFinEquiv.symm oi).1
            (Fin.castLE (finProdFinEquiv.symm oi).2.isLt.le i')
          exact (getD_of_prefix_agreement hrs ((emitFinRegs_prefix ..).trans (emitReg_prefix ..))
            h.1 h.2.1).trans (step.width_ownerHalfArc ..)))
      (fun oi => ((Nat.le_add_right _ _).trans (step.halfOffset_end N v owners _ _)).trans hfibLe)
  have hr0 : RegHolds bound halo r0.2 r0.1 0 := .emitReg_const (Nat.zero_le _)
  have h20 : RegHolds bound halo r0.2 r2.1 _ :=
    hr2.mono ((emitFinRegs_prefix ..).trans (emitReg_prefix ..))
  exact ⟨h20.1, h20.getD hpref, hr0.1, hr0.getD hpref, hr0.regVal hpref, fun o i =>
    ((hr3 (finProdFinEquiv (o, i))).regVal ((emitReg_prefix ..).trans hpref)).trans
      (by rw [Equiv.symm_apply_apply])⟩

/-! ### Part 2: Private supply-word registers -/

/-- Private supply-word register bundle emitted after `emitShrinkFiberRegs`. -/
structure ShrinkPrivRegs (pc : ℕ) where
  privW : Fin pc → ℕ
  privateW : ℕ
  privOff : Fin pc → ℕ
  hiddenR : ℕ
  prog : List CompactReg

def shrinkPrivRegCount (pc : ℕ) : ℕ :=
  3 * pc + pc + 1 + pc + 1

section PrivRegs

variable (res power : ℕ) (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) {pc : ℕ}
  (privOrder : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
    Private step.layout a.val.2) ≃ Fin pc)
  (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
  (payReg : step.geometry.Motif → Supply → ℕ) (fiberWReg : ℕ) (prog : List CompactReg)

/-- Emit `privW`, `privateW`, `privOff`, and `hiddenR` for the private words at `v`. -/
def emitShrinkPrivRegs : ShrinkPrivRegs pc :=
  let b := step.emitMotifBatch res power (fun i : Fin pc => (privOrder.symm i).1.val.1) inReg prog
  let r1 := emitFinRegs (fun i : Fin pc =>
    .linear (b.cop i) power (payReg (privOrder.symm i).1.val.1 (privOrder.symm i).2.val)) b.prog
  let r2 := emitReg r1.2 (.sum (List.ofFn r1.1))
  let r3 := emitFinRegs (fun i : Fin pc =>
    .sum (fiberWReg :: List.ofFn fun i' : Fin i.val => r1.1 (Fin.castLE i.isLt.le i'))) r2.2
  let r4 := emitReg r3.2 (.sum [fiberWReg, r2.1])
  ⟨r1.1, r2.1, r3.1, r4.1, r4.2⟩

theorem emitShrinkPrivRegs_prefix :
    prog <+: (step.emitShrinkPrivRegs res power v privOrder inReg payReg fiberWReg prog).prog :=
  ((((step.emitMotifBatch_prefix ..).trans (emitFinRegs_prefix ..)).trans
    (emitReg_prefix ..)).trans (emitFinRegs_prefix ..)).trans (emitReg_prefix ..)

theorem emitShrinkPrivRegs_length :
    (step.emitShrinkPrivRegs res power v privOrder inReg payReg fiberWReg prog).prog.length =
      prog.length + shrinkPrivRegCount pc := by
  unfold emitShrinkPrivRegs shrinkPrivRegCount
  simp only [emitFinRegs_length, emitReg, List.length_append, List.length_singleton,
    step.emitMotifBatch_length]; ring

theorem emitShrinkPrivRegs_bounded {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hin : ∀ a, inReg a ≤ M) (hpay : ∀ m e, payReg m e ≤ M) (hfib : fiberWReg ≤ M)
    (hL : max (quarter (2 ^ j)) (max (pc + 1) 2) ≤ L)
    (hM : max (prog.length + shrinkPrivRegCount pc)
      (max (3 * quarter (2 ^ j)) (max (power * res) power)) ≤ M) :
    let priv := step.emitShrinkPrivRegs res power v privOrder inReg payReg fiberWReg prog
    (∀ g ∈ priv.prog, g.Bounded M L B_bits) ∧
    (∀ i, priv.privW i ≤ M) ∧ (∀ i, priv.privOff i ≤ M) ∧ priv.hiddenR ≤ M := by
  unfold emitShrinkPrivRegs; extract_lets b r1 r2 r3 r4
  have hl4 : r4.2.length ≤ M :=
    (step.emitShrinkPrivRegs_length
      res power v privOrder inReg payReg fiberWReg prog).trans_le (le_of_max_le_left hM)
  have h4_le : r3.2.length ≤ M := (emitReg_prefix ..).length_le.trans hl4
  obtain ⟨hl2, h3_le⟩ := emitFinRegs_le_of_length_le h4_le
  have h2_le : r1.2.length ≤ M := (emitReg_prefix ..).length_le.trans hl2
  obtain ⟨hb, h1_le⟩ := emitFinRegs_le_of_length_le h2_le
  simp only [max_le_iff] at hL hM
  obtain ⟨hq, hpc, htwo⟩ := hL; obtain ⟨_, hq', hpr, hpow⟩ := hM
  obtain ⟨hpB, _, _, hcop⟩ := step.emitMotifBatch_bounded res power
    (fun i : Fin pc => (privOrder.symm i).1.val.1) inReg prog hp hin (max_le hq htwo)
    (max_le ((step.emitMotifBatch_length ..).symm.trans_le hb) (max_le hq' hpr))
  have hp1 : ∀ g ∈ r1.2, g.Bounded M L B_bits :=
    emitFinRegs_bounded _ _ hpB fun i => ⟨hcop i, hpow, hpay _ _⟩
  have hp2 : ∀ g ∈ r2.2, g.Bounded M L B_bits :=
    emitReg_bounded hp1 (.sum_ofFn ((Nat.le_succ _).trans hpc) h1_le)
  have hp3 : ∀ g ∈ r3.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp2 fun i =>
    .sum_cons_ofFn ((Nat.succ_le_succ i.isLt.le).trans hpc) hfib fun _ => h1_le _
  exact ⟨emitReg_bounded hp3 (.sum_pair htwo hfib h2_le), h1_le, h3_le, h4_le⟩

end PrivRegs

theorem emitShrinkPrivRegs_sound {K : Type} [Field K] (S : ShrinkGrid K) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    {oc pc : ℕ} (owners : {u // step.place u = v} ≃ Fin oc)
    (privOrder : ((a : step.geometry.LocalSite step.layout (step.outputNumbering.nodes.symm v)) ×
      Private step.layout a.val.2) ≃ Fin pc)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    (payReg : step.geometry.Motif → Supply → ℕ)
    (fiberWReg : ℕ)
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog prog' : List CompactReg}
    (hpref : (step.emitShrinkPrivRegs S.resolution S.power v privOrder inReg payReg
      fiberWReg prog).prog <+: prog')
    (hfib : fiberWReg < prog.length ∧
      (runCompactRegs bound halo prog).getD fiberWReg 0 = step.fiberWidth N v owners ∧
      step.fiberWidth N v owners ≤ oc * ((2 ^ j + 2 ^ j) * Wmax))
    (hinAb : ∀ i k, inReg (step.motifAbArc (privOrder.symm i).1.val.1 k) < prog.length ∧
      (runCompactRegs bound halo prog).getD
          (inReg (step.motifAbArc (privOrder.symm i).1.val.1 k)) 0 =
        N.width (step.motifAbArc (privOrder.symm i).1.val.1 k) ∧
      N.width (step.motifAbArc (privOrder.symm i).1.val.1 k) ≤ Wmax)
    (hinCd : ∀ i, inReg (step.motifCdArc (privOrder.symm i).1.val.1) < prog.length ∧
      (runCompactRegs bound halo prog).getD (inReg (step.motifCdArc (privOrder.symm i).1.val.1)) 0 =
        N.width (step.motifCdArc (privOrder.symm i).1.val.1) ∧
      N.width (step.motifCdArc (privOrder.symm i).1.val.1) ≤ Wmax)
    (hpay : ∀ i, payReg (privOrder.symm i).1.val.1 (privOrder.symm i).2.val < prog.length ∧
      (runCompactRegs bound halo prog).getD
        (payReg (privOrder.symm i).1.val.1 (privOrder.symm i).2.val) 0 =
        ((grid.choice (privOrder.symm i).1.val.1).val (privOrder.symm i).2.val).val ∧
      ((grid.choice (privOrder.symm i).1.val.1).val (privOrder.symm i).2.val).val ≤ WordMax)
    (hbd : oc * ((2 ^ j + 2 ^ j) * Wmax) +
      (pc + 1) * ((quarter (2 ^ j) * Wmax + Wmax + 1) * (S.power + 1) + WordMax) ≤ bound) :
    let priv := step.emitShrinkPrivRegs S.resolution S.power v privOrder inReg payReg fiberWReg prog
    let regs' := runCompactRegs bound halo prog'
    (∀ i, regVal bound regs' (priv.privW i) = step.privWidth N term v privOrder i) ∧
    (∀ i, regVal bound regs' (priv.privOff i) = step.privOffset N term v owners privOrder i) ∧
    regVal bound regs' priv.hiddenR =
      step.fiberWidth N v owners + step.privateWidth N term v privOrder := by
  set U := (quarter (2 ^ j) * Wmax + Wmax + 1) * (S.power + 1) + WordMax
  have hU_le : U ≤ bound :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos pc)).trans ((Nat.le_add_left ..).trans hbd)
  have hbd_dem : quarter (2 ^ j) * Wmax + Wmax + 1 ≤ bound :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans ((Nat.le_add_right ..).trans hU_le)
  have hprivLe (i) : step.privWidth N term v privOrder i ≤ U :=
    (step.motifBounds S N (privOrder.symm i).1.val.1
      (fun k => (hinAb i k).2.2) (hinCd i).2.2).width horder grid (hpay i).2.2
  have hprivSumLe : step.privateWidth N term v privOrder ≤ pc * U := by
    simpa [privateWidth] using Finset.sum_le_sum (s := Finset.univ) fun i _ => hprivLe i
  have hhidLe : step.fiberWidth N v owners + step.privateWidth N term v privOrder ≤ bound := by
    have h1 : pc * U ≤ (pc + 1) * U := Nat.mul_le_mul_right U (Nat.le_succ pc)
    have h2 := hfib.2.2; omega
  unfold emitShrinkPrivRegs at hpref ⊢
  extract_lets b r1 r2 r3 r4 at hpref
  have hbS := step.emitMotifBatch_sound S N (fun i : Fin pc => (privOrder.symm i).1.val.1) inReg
    (List.prefix_refl b.prog) hinAb hinCd hbd_dem
  have hr1 (i) : RegHolds bound halo r1.2 (r1.1 i) (step.privWidth N term v privOrder i) := by
    unfold privWidth; rw [step.term_width_eq_grid S N term horder grid]
    exact RegHolds.emitFinRegs_linear (fun i => hbS.2.2 i)
      (fun i => RegHolds.mono (step.emitMotifBatch_prefix ..) ⟨(hpay i).1, (hpay i).2.1⟩)
      (fun i => by
        rw [← step.term_width_eq_grid S N term horder grid]; exact (hprivLe i).trans hU_le) i
  have hr2 : RegHolds bound halo r2.2 r2.1 (step.privateWidth N term v privOrder) :=
    RegHolds.emitReg_sum_ofFn hr1 ((Nat.le_add_left ..).trans hhidLe)
  have hp02 : prog <+: r2.2 :=
    ((step.emitMotifBatch_prefix ..).trans (emitFinRegs_prefix ..)).trans (emitReg_prefix ..)
  have hr3 (i) : RegHolds bound halo r3.2 (r3.1 i)
      (step.privOffset N term v owners privOrder i) :=
    ⟨emitFinRegs_lt .., getD_runCompactRegs_offsetsFrom fiberWReg r1.1
      (step.privWidth N term v privOrder) id hp02 (emitReg_prefix ..) hfib.1 hfib.2.1 hr1 hhidLe i⟩
  have hr4 : RegHolds bound halo r4.2 r4.1
      (step.fiberWidth N v owners + step.privateWidth N term v privOrder) :=
    .emitReg_sum_pair (RegHolds.mono (hp02.trans (emitFinRegs_prefix ..)) ⟨hfib.1, hfib.2.1⟩)
      (hr2.mono (emitFinRegs_prefix ..)) hhidLe
  have h3' : r3.2 <+: prog' := (emitReg_prefix ..).trans hpref
  exact ⟨fun i => (hr1 i).regVal (((emitReg_prefix ..).trans (emitFinRegs_prefix ..)).trans h3'),
    fun i => (hr3 i).regVal h3', hr4.regVal hpref⟩

/-! ### Part 3: Output received-wire registers -/

/-- Named step functions for output half-wire register emission (avoids anonymous `match`es). -/
def shrinkOutAbTotReg (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (s : Fin (out + out)) : CompactReg :=
  match step.outputNumbering.edges.symm (B.halfArc v (finSumFinEquiv.symm s)) with
  | .inl ⟨_, m, _⟩ =>
    .sum (List.ofFn fun k : Fin (quarter (2 ^ j)) => inReg (step.motifAbArc m k))
  | .inr _ => .const 0

def shrinkOutDemAbReg (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (abTot : Fin (out + out) → ℕ) (s : Fin (out + out)) : CompactReg :=
  match step.outputNumbering.edges.symm (B.halfArc v (finSumFinEquiv.symm s)) with
  | .inl ⟨_, m, _⟩ =>
    .balanced (abTot s) (3 * quarter (2 ^ j))
      ((relativeBundleOrder step.geometry).motifOrder.symm m).2.val
  | .inr _ => .const 0

def shrinkOutCopReg (res power : ℕ) (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (demAb : Fin (out + out) → ℕ)
    (s : Fin (out + out)) : CompactReg :=
  match step.outputNumbering.edges.symm (B.halfArc v (finSumFinEquiv.symm s)) with
  | .inl ⟨_, m, _⟩ => .gridCopies [demAb s, inReg (step.motifCdArc m)] (power * res)
  | .inr _ => .const 0

def shrinkOutSupReg (power : ℕ) (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (payReg : step.geometry.Motif → Supply → ℕ) (cop : Fin (out + out) → ℕ)
    (s : Fin (out + out)) : CompactReg :=
  match step.outputNumbering.edges.symm (B.halfArc v (finSumFinEquiv.symm s)) with
  | .inl ⟨e, m, _⟩ => .linear (cop s) power (payReg m e)
  | .inr _ => .const 0

def shrinkOutHalfReg (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (sup : Fin (out + out) → ℕ) (s : Fin (out + out)) : CompactReg :=
  match step.outputNumbering.edges.symm (B.halfArc v (finSumFinEquiv.symm s)) with
  | .inl ⟨e, _, idx⟩ => .balanced (sup s) (keptCount (2 ^ j) out step.layout e) idx.val
  | .inr _ => .const 0

/-- Output received-wire register bundle for a shrinking leaf. -/
structure ShrinkOutRegs (out : ℕ) where
  outHalfW : Fin (out + out) → ℕ
  recvOff : Fin (out + out) → ℕ
  prog : List CompactReg

def shrinkOutRegCount (out : ℕ) : ℕ :=
  6 * (out + out)

section OutRegs

variable (res power : ℕ) (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
  (payReg : step.geometry.Motif → Supply → ℕ) (prog : List CompactReg)

/-- Emit `outHalfW` and `recvOff` for all `out + out` oriented output half-wires at `v`. -/
def emitShrinkOutRegs : ShrinkOutRegs out :=
  let r1 := emitFinRegs (step.shrinkOutAbTotReg v inReg) prog
  let r2 := emitFinRegs (step.shrinkOutDemAbReg v r1.1) r1.2
  let r3 := emitFinRegs (step.shrinkOutCopReg res power v inReg r2.1) r2.2
  let r4 := emitFinRegs (step.shrinkOutSupReg power v payReg r3.1) r3.2
  let r5 := emitFinRegs (step.shrinkOutHalfReg v r4.1) r4.2
  let r6 := emitFinRegs (fun s : Fin (out + out) =>
    .sum (List.ofFn fun i : Fin s.val => r5.1 (Fin.castLE s.isLt.le i))) r5.2
  ⟨r5.1, r6.1, r6.2⟩

theorem emitShrinkOutRegs_prefix :
    prog <+: (step.emitShrinkOutRegs res power v inReg payReg prog).prog :=
  (((((emitFinRegs_prefix ..).trans (emitFinRegs_prefix ..)).trans
    (emitFinRegs_prefix ..)).trans (emitFinRegs_prefix ..)).trans
    (emitFinRegs_prefix ..)).trans (emitFinRegs_prefix ..)

theorem emitShrinkOutRegs_length :
    (step.emitShrinkOutRegs res power v inReg payReg prog).prog.length =
      prog.length + shrinkOutRegCount out := by
  unfold emitShrinkOutRegs shrinkOutRegCount; simp only [emitFinRegs_length]; ring

theorem emitShrinkOutRegs_bounded {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hin : ∀ a, inReg a ≤ M) (hpay : ∀ m e, payReg m e ≤ M)
    (hL : max (quarter (2 ^ j)) (max (out + out) 2) ≤ L)
    (hM : max (prog.length + shrinkOutRegCount out)
      (max (3 * quarter (2 ^ j)) (max (maxKeptCount j out) (max (power * res) power))) ≤ M) :
    let outR := step.emitShrinkOutRegs res power v inReg payReg prog
    (∀ g ∈ outR.prog, g.Bounded M L B_bits) ∧
    (∀ s, outR.outHalfW s ≤ M) ∧ (∀ s, outR.recvOff s ≤ M) := by
  unfold emitShrinkOutRegs; extract_lets r1 r2 r3 r4 r5 r6
  have hl6 : r6.2.length ≤ M :=
    (step.emitShrinkOutRegs_length res power v inReg payReg prog).trans_le (le_of_max_le_left hM)
  obtain ⟨hl5, h6_le⟩ := emitFinRegs_le_of_length_le hl6
  obtain ⟨hl4, h5_le⟩ := emitFinRegs_le_of_length_le hl5
  obtain ⟨hl3, h4_le⟩ := emitFinRegs_le_of_length_le hl4
  obtain ⟨hl2, h3_le⟩ := emitFinRegs_le_of_length_le hl3
  obtain ⟨hl1, h2_le⟩ := emitFinRegs_le_of_length_le hl2
  obtain ⟨-, h1_le⟩ := emitFinRegs_le_of_length_le hl1
  simp only [max_le_iff] at hL hM
  obtain ⟨hq, hout, htwo⟩ := hL; obtain ⟨_, hq', hmax, hpr, hpow⟩ := hM
  refine ⟨emitFinRegs_bounded _ _ ?_ (fun s =>
    .sum_ofFn (s.isLt.le.trans hout) fun _ => h5_le _), h5_le, h6_le⟩
  iterate 5 refine emitFinRegs_bounded _ _ ?_ ?_
  · exact hp
  all_goals
    intro s
    simp only [shrinkOutAbTotReg, shrinkOutDemAbReg, shrinkOutCopReg,
      shrinkOutSupReg, shrinkOutHalfReg]
    rcases step.outputNumbering.edges.symm (B.halfArc v (finSumFinEquiv.symm s)) with
      ⟨e, m, idx⟩ | _
    case inr => exact Nat.zero_le _
  · exact .sum_ofFn hq fun _ => hin _
  · exact ⟨h1_le s, hq',
      ((relativeBundleOrder step.geometry).motifOrder.symm m).2.isLt.le.trans hq'⟩
  · exact ⟨by simpa using htwo, by simpa [hin] using h2_le s, hpr⟩
  · exact ⟨h3_le s, hpow, hpay m e⟩
  · have hkc := (keptCount_le_maxKeptCount j out step.layout e).trans hmax
    exact ⟨h4_le s, hkc, idx.isLt.le.trans hkc⟩

end OutRegs

theorem emitShrinkOutRegs_sound {K : Type} [Field K] (S : ShrinkGrid K) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    (payReg : step.geometry.Motif → Supply → ℕ)
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog prog' : List CompactReg}
    (hpref : (step.emitShrinkOutRegs S.resolution S.power v inReg payReg prog).prog <+: prog')
    (hin : ∀ a, step.HaloDart (relativeBundleOrder step.geometry) v
        (step.inputNumbering.edges a) →
      inReg a < prog.length ∧
      (runCompactRegs bound halo prog).getD (inReg a) 0 = N.width a ∧ N.width a ≤ Wmax)
    (hpay : ∀ m s, step.geometry.roleSite step.layout m s = step.outputNumbering.nodes.symm v →
      ∀ e, payReg m e < prog.length ∧
        (runCompactRegs bound halo prog).getD (payReg m e) 0 = ((grid.choice m).val e).val ∧
        ((grid.choice m).val e).val ≤ WordMax)
    (hbd : (out + out + 1) * ((quarter (2 ^ j) * Wmax + Wmax + 1) * (S.power + 1) + WordMax) ≤
      bound) :
    let outR := step.emitShrinkOutRegs S.resolution S.power v inReg payReg prog
    let regs' := runCompactRegs bound halo prog'
    (∀ s : Fin (out + out), regVal bound regs' (outR.outHalfW s) =
      levelRecWidth B v (step.outputNumbering.network term.network).width s) ∧
    (∀ s : Fin (out + out), regVal bound regs' (outR.recvOff s) =
      Packing.offset
        (levelRecWidth B v (step.outputNumbering.network term.network).width) id s) := by
  set U := (quarter (2 ^ j) * Wmax + Wmax + 1) * (S.power + 1) + WordMax
  have hU_le : U ≤ bound := (Nat.le_mul_of_pos_left U (Nat.succ_pos _)).trans hbd
  have hdem : quarter (2 ^ j) * Wmax + Wmax + 1 ≤ bound :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos S.power)).trans ((Nat.le_add_right ..).trans hU_le)
  have htotal : quarter (2 ^ j) * Wmax ≤ bound := by omega
  unfold emitShrinkOutRegs at hpref ⊢
  extract_lets r1 r2 r3 r4 r5 r6 at hpref
  let widths := levelRecWidth B v (step.outputNumbering.network term.network).width
  have hwidth (s : Fin (out + out)) :
      RegHolds bound halo r5.2 (r5.1 s) (widths s) ∧ widths s ≤ U := by
    refine ⟨⟨emitFinRegs_lt .., ?_⟩, ?_⟩
    · change _ = step.geometry.paddedWidth term.width
        (step.outputNumbering.edges.symm (B.halfArc v (finSumFinEquiv.symm s)))
      cases hs : step.outputNumbering.edges.symm (B.halfArc v (finSumFinEquiv.symm s)) with
      | inr _ =>
        exact getD_runCompactRegs_emitFinRegs_at _ s
          (fun _ _ => by rw [shrinkOutHalfReg, hs]; rfl) (Nat.zero_le _)
      | inl sl =>
        rcases sl with ⟨e, m, idx⟩
        obtain ⟨site', hsite⟩ := step.roleSite_of_halfArc v (finSumFinEquiv.symm s) hs
        have hAb (k) := hin (step.motifAbArc m k)
          (Or.inr ⟨m, site', hsite, step.demandDart_motifAbArc m k⟩)
        have hCd := hin (step.motifCdArc m) (Or.inr ⟨m, site', hsite, step.demandDart_motifCdArc m⟩)
        have hP := hpay m site' hsite e
        have hsize := step.motifBounds S N m (fun k => (hAb k).2.2) hCd.2.2
        have hsup := hsize.width horder grid hP.2.2
        have h1 : RegHolds bound halo r1.2 (r1.1 s) (∑ k, N.width (step.motifAbArc m k)) :=
          ⟨emitFinRegs_lt .., getD_runCompactRegs_emitFinRegs_at _ s (fun _ hrs => by
            rw [shrinkOutAbTotReg, hs]
            exact CompactReg.evalRaw_sum_ofFn fun k => (hrs _ (hAb k).1).trans (hAb k).2.1)
            (hsize.total.trans htotal)⟩
        let demand := (relativeBundleOrder step.geometry).demandAt (step.inputNetwork N).width m
        have h2 : RegHolds bound halo r2.2 (r2.1 s) (demand .ab) :=
          ⟨emitFinRegs_lt .., getD_runCompactRegs_emitFinRegs_at _ s (fun _ hrs => by
            rw [shrinkOutDemAbReg, hs]
            simp only [CompactReg.evalRaw, (hrs _ h1.1).trans h1.2]; rfl)
            (hsize.ab.trans htotal)⟩
        have h3 : RegHolds bound halo r3.2 (r3.1 s) (gridCopies demand S.resolution S.power) :=
          ⟨emitFinRegs_lt .., getD_runCompactRegs_emitFinRegs_at _ s (fun _ hrs => by
            rw [shrinkOutCopReg, hs]
            simp only [CompactReg.evalRaw, List.map_cons, List.map_nil, listMax_pair,
              (hrs _ h2.1).trans h2.2,
              getD_of_prefix_agreement hrs ((emitFinRegs_prefix ..).trans (emitFinRegs_prefix ..))
                hCd.1 hCd.2.1]; rfl) (hsize.copies.trans hdem)⟩
        have h4 : RegHolds bound halo r4.2 (r4.1 s) (term.width m e) :=
          ⟨emitFinRegs_lt .., getD_runCompactRegs_emitFinRegs_at _ s (fun _ hrs => by
            rw [shrinkOutSupReg, hs]
            simp only [CompactReg.evalRaw]
            rw [(hrs _ h3.1).trans h3.2,
              getD_of_prefix_agreement hrs (((emitFinRegs_prefix ..).trans
                (emitFinRegs_prefix ..)).trans (emitFinRegs_prefix ..))
                hP.1 hP.2.1, step.term_width_eq_grid S N term horder grid]) (hsup.trans hU_le)⟩
        exact getD_runCompactRegs_emitFinRegs_at _ s (fun _ hrs => by
          rw [shrinkOutHalfReg, hs]; simp only [CompactReg.evalRaw, (hrs _ h4.1).trans h4.2]; rfl)
          (((Nat.le_add_left ..).trans ((pieceOffset_add_le _ idx).trans hsup)).trans hU_le)
    · change step.geometry.paddedWidth term.width
        (step.outputNumbering.edges.symm (B.halfArc v (finSumFinEquiv.symm s))) ≤ U
      cases hs : step.outputNumbering.edges.symm (B.halfArc v (finSumFinEquiv.symm s)) with
      | inr _ => exact Nat.zero_le _
      | inl sl =>
        rcases sl with ⟨e, m, idx⟩
        obtain ⟨site', hsite⟩ := step.roleSite_of_halfArc v (finSumFinEquiv.symm s) hs
        have hsup := (step.motifBounds S N m
          (fun k => (hin _ (Or.inr ⟨m, site', hsite, step.demandDart_motifAbArc m k⟩)).2.2)
          (hin _ (Or.inr ⟨m, site', hsite, step.demandDart_motifCdArc m⟩)).2.2).width
          horder grid (hpay m site' hsite e).2.2
        exact (Nat.le_add_left ..).trans ((pieceOffset_add_le _ idx).trans hsup)
  have houtSumLe : ∑ s, widths s ≤ bound :=
    ((Finset.sum_le_sum fun s _ => (hwidth s).2).trans_eq (by simp)).trans
      ((Nat.mul_le_mul_right U (Nat.le_succ _)).trans hbd)
  have hr6 (s) : RegHolds bound halo r6.2 (r6.1 s) (Packing.offset widths id s) :=
    ⟨emitFinRegs_lt .., getD_runCompactRegs_offsets r5.1 widths (fun s => (hwidth s).1) houtSumLe s⟩
  exact ⟨fun s => (hwidth s).1.regVal ((emitFinRegs_prefix ..).trans hpref),
    fun s => (hr6 s).regVal hpref⟩

/-! ### Part 4: Local-map registers (split into DirRegs and PadRegs) -/

/-- Named helper for the per-party chunk register (`power * dir` or `0`). -/
def shrinkChunkReg (power zeroR : ℕ) (dirAb dirCd : ℕ) : Party → CompactReg
  | .a | .b => .linear dirAb power zeroR
  | .c | .d => .linear dirCd power zeroR
  | .m | .n => .const 0

/-- Named helper for the per-party original demand register. -/
def shrinkDemandWReg (zeroR demAb demCd : ℕ) : Party → ℕ
  | .a | .b => demAb
  | .c | .d => demCd
  | .m | .n => zeroR

/-- First half of local-map registers: motif batch, directions, and AB balanced offsets. -/
structure ShrinkMapDirRegs (mc : ℕ) where
  demAb : Fin mc → ℕ
  cop : Fin mc → ℕ
  dirAb : Fin mc → ℕ
  dirCd : Fin mc → ℕ
  abOff : Fin mc → ℕ
  prog : List CompactReg

section AbOffRegs

variable (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) {mc : ℕ}
  (mapOrder : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) ≃ Fin mc)
  (abTot : Fin mc → ℕ) (prog : List CompactReg)

/-- Helper emitting `abOff` (balanced-block prefix sums of `abTot`) for each local map. -/
def emitShrinkAbOffRegs : (Fin mc → ℕ) × List CompactReg :=
  let r3 := emitFinRegs (fun kt : Fin (mc * (3 * quarter (2 ^ j))) =>
    let p := finProdFinEquiv.symm kt
    .balanced (abTot p.1) (3 * quarter (2 ^ j)) p.2.val) prog
  let r4 := emitFinRegs (fun k : Fin mc =>
    let bi := (relativeBundleOrder step.geometry).motifOrder.symm (mapOrder.symm k).motif
    .sum (List.ofFn fun t : Fin bi.2.val =>
      r3.1 (finProdFinEquiv (k, Fin.castLE bi.2.isLt.le t)))) r3.2
  (r4.1, r4.2)

theorem emitShrinkAbOffRegs_prefix :
    prog <+: (step.emitShrinkAbOffRegs v mapOrder abTot prog).2 :=
  (emitFinRegs_prefix ..).trans (emitFinRegs_prefix ..)

theorem emitShrinkAbOffRegs_length :
    (step.emitShrinkAbOffRegs v mapOrder abTot prog).2.length =
      prog.length + mc * (3 * quarter (2 ^ j)) + mc := by
  unfold emitShrinkAbOffRegs; simp only [emitFinRegs_length]

theorem emitShrinkAbOffRegs_bounded {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits) (htot : ∀ k, abTot k ≤ M)
    (hL : 3 * quarter (2 ^ j) ≤ L)
    (hM : max (prog.length + mc * (3 * quarter (2 ^ j)) + mc) (3 * quarter (2 ^ j)) ≤ M) :
    (∀ g ∈ (step.emitShrinkAbOffRegs v mapOrder abTot prog).2, g.Bounded M L B_bits) ∧
    (∀ k, (step.emitShrinkAbOffRegs v mapOrder abTot prog).1 k ≤ M) := by
  unfold emitShrinkAbOffRegs; extract_lets r3 r4
  have hl4 : r4.2.length ≤ M :=
    (step.emitShrinkAbOffRegs_length v mapOrder abTot prog).trans_le (le_of_max_le_left hM)
  obtain ⟨hl3, h4_le⟩ := emitFinRegs_le_of_length_le hl4
  obtain ⟨-, h3_le⟩ := emitFinRegs_le_of_length_le hl3
  have hp3 : ∀ g ∈ r3.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp fun kt =>
    ⟨htot _, le_of_max_le_right hM,
      (finProdFinEquiv.symm kt).2.isLt.le.trans (le_of_max_le_right hM)⟩
  have hp4 : ∀ g ∈ r4.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp3 fun k =>
    .sum_ofFn (((relativeBundleOrder step.geometry).motifOrder.symm
      (mapOrder.symm k).motif).2.isLt.le.trans hL) fun _ => h3_le _
  exact ⟨hp4, h4_le⟩

end AbOffRegs

theorem emitShrinkAbOffRegs_sound {K : Type} [Field K] (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) {mc : ℕ}
    (mapOrder : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) ≃ Fin mc)
    (abTot : Fin mc → ℕ)
    {bound Wmax : ℕ} {halo : List Bool} {prog prog' : List CompactReg}
    (hpref : (step.emitShrinkAbOffRegs v mapOrder abTot prog).2 <+: prog')
    (htot : ∀ k, abTot k < prog.length ∧
      (runCompactRegs bound halo prog).getD (abTot k) 0 =
        ∑ i : Fin (quarter (2 ^ j)), N.width (step.motifAbArc (mapOrder.symm k).motif i) ∧
      (∑ i : Fin (quarter (2 ^ j)), N.width (step.motifAbArc (mapOrder.symm k).motif i)) ≤
        quarter (2 ^ j) * Wmax)
    (hbd : quarter (2 ^ j) * Wmax ≤ bound) :
    ∀ k, regVal bound (runCompactRegs bound halo prog')
        ((step.emitShrinkAbOffRegs v mapOrder abTot prog).1 k) =
      Packing.offset
        (fun i => balancedBlockSize (step.abTape v N term (mapOrder.symm k)).extent
          (3 * quarter (2 ^ j)) i) id
        (term.order.motifOrder.symm (mapOrder.symm k).motif).2 := by
  have hextent (k) : (step.abTape v N term (mapOrder.symm k)).extent =
      ∑ i : Fin (quarter (2 ^ j)), N.width (step.motifAbArc (mapOrder.symm k).motif i) :=
    Finset.sum_congr rfl fun _ _ => by simp only [abTape, horder]; rfl
  unfold emitShrinkAbOffRegs at hpref ⊢
  extract_lets r3 r4 at hpref
  have hr3 : ∀ kt, RegHolds bound halo r3.2 (r3.1 kt)
      (balancedBlockSize
        (∑ i : Fin (quarter (2 ^ j)), N.width (step.motifAbArc
          (mapOrder.symm (finProdFinEquiv.symm kt).1).motif i))
        (3 * quarter (2 ^ j)) (finProdFinEquiv.symm kt).2) := fun kt => by
    unfold balancedBlockSize
    exact RegHolds.emitFinRegs_balanced
      (fun kt => let p := finProdFinEquiv.symm kt; ⟨(htot p.1).1, (htot p.1).2.1⟩)
      (fun kt => let p := finProdFinEquiv.symm kt
        (Nat.le_add_left ..).trans ((pieceOffset_add_le _ p.2).trans ((htot p.1).2.2.trans hbd))) kt
  have hr4 : ∀ k, RegHolds bound halo r4.2 (r4.1 k)
      (Packing.offset
        (fun i => balancedBlockSize
          (∑ u : Fin (quarter (2 ^ j)), N.width (step.motifAbArc (mapOrder.symm k).motif u))
          (3 * quarter (2 ^ j)) i) id
        ((relativeBundleOrder step.geometry).motifOrder.symm (mapOrder.symm k).motif).2) :=
    RegHolds.of_emitFinRegs _ _ (fun k _ hrs => by
      rw [Packing.offset_id_eq_sum]
      refine CompactReg.evalRaw_sum_ofFn fun t => ?_
      have h := hr3 (finProdFinEquiv (k, Fin.castLE
        ((relativeBundleOrder step.geometry).motifOrder.symm (mapOrder.symm k).motif).2.isLt.le t))
      rw [hrs _ h.1, h.2, Equiv.symm_apply_apply])
      (fun k => (Nat.le_add_right ..).trans ((pieceOffset_add_le _ _).trans
        ((htot k).2.2.trans hbd)))
  intro k
  exact (hr4 k).regVal hpref |>.trans (by rw [hextent k, horder])

def shrinkMapDirRegCount (mc j : ℕ) : ℕ :=
  3 * mc + mc + mc + mc * (3 * quarter (2 ^ j)) + mc

section MapDirRegs

variable (res power : ℕ) (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) {mc : ℕ}
  (mapOrder : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) ≃ Fin mc)
  (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ) (prog : List CompactReg)

/-- Emit motif batch, `(dirAb, dirCd)`, and balanced AB slice offsets for all `mc` local maps. -/
def emitShrinkMapDirRegs : ShrinkMapDirRegs mc :=
  let b := step.emitMotifBatch res power (fun k : Fin mc => (mapOrder.symm k).motif) inReg prog
  let r1 := emitFinRegs (fun k : Fin mc => .gridDir (b.demAb k) (b.cop k) power) b.prog
  let r2 := emitFinRegs (fun k : Fin mc =>
    .gridDir (inReg (step.motifCdArc (mapOrder.symm k).motif)) (b.cop k) power) r1.2
  let ab := step.emitShrinkAbOffRegs v mapOrder b.abTot r2.2
  ⟨b.demAb, b.cop, r1.1, r2.1, ab.1, ab.2⟩

theorem emitShrinkMapDirRegs_prefix :
    prog <+: (step.emitShrinkMapDirRegs res power v mapOrder inReg prog).prog :=
  (((step.emitMotifBatch_prefix ..).trans (emitFinRegs_prefix ..)).trans
    (emitFinRegs_prefix ..)).trans (step.emitShrinkAbOffRegs_prefix ..)

theorem emitShrinkMapDirRegs_length :
    (step.emitShrinkMapDirRegs res power v mapOrder inReg prog).prog.length =
      prog.length + shrinkMapDirRegCount mc j := by
  unfold emitShrinkMapDirRegs shrinkMapDirRegCount
  simp only [emitFinRegs_length, step.emitMotifBatch_length, step.emitShrinkAbOffRegs_length]; ring

theorem emitShrinkMapDirRegs_bounded {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits) (hin : ∀ a, inReg a ≤ M)
    (hL : max (3 * quarter (2 ^ j)) 2 ≤ L)
    (hM : max (prog.length + shrinkMapDirRegCount mc j)
      (max (3 * quarter (2 ^ j)) (max (power * res) power)) ≤ M) :
    let d := step.emitShrinkMapDirRegs res power v mapOrder inReg prog
    (∀ g ∈ d.prog, g.Bounded M L B_bits) ∧
    (∀ k, d.demAb k ≤ M) ∧ (∀ k, d.cop k ≤ M) ∧
    (∀ k, d.dirAb k ≤ M) ∧ (∀ k, d.dirCd k ≤ M) ∧ (∀ k, d.abOff k ≤ M) := by
  unfold emitShrinkMapDirRegs; extract_lets b r1 r2 ab
  have hfinal : ab.2.length ≤ M :=
    (step.emitShrinkMapDirRegs_length res power v mapOrder inReg prog).trans_le
      (le_of_max_le_left hM)
  have hlen : r2.2.length ≤ M :=
    (step.emitShrinkAbOffRegs_prefix v mapOrder b.abTot r2.2).length_le.trans hfinal
  obtain ⟨hprev, h2_le⟩ := emitFinRegs_le_of_length_le hlen
  obtain ⟨hb, h1_le⟩ := emitFinRegs_le_of_length_le hprev
  simp only [max_le_iff] at hL hM
  obtain ⟨_, hq, hpr, hpow⟩ := hM
  have hqL := (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans hL.1
  obtain ⟨hpB, htot, hdem, hcop⟩ :=
    step.emitMotifBatch_bounded res power (fun k : Fin mc => (mapOrder.symm k).motif)
      inReg prog hp hin (max_le hqL hL.2)
      (max_le ((step.emitMotifBatch_length ..).symm.trans_le hb) (max_le hq hpr))
  have hp1 : ∀ g ∈ r1.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hpB fun k =>
    ⟨hdem k, hcop k, hpow⟩
  have hp2 : ∀ g ∈ r2.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp1 fun k =>
    ⟨hin _, hcop k, hpow⟩
  have habB := step.emitShrinkAbOffRegs_bounded v mapOrder b.abTot r2.2 hp2 htot
    hL.1 (max_le ((step.emitShrinkAbOffRegs_length ..).symm.trans_le hfinal) hq)
  exact ⟨habB.1, hdem, hcop, h1_le, h2_le, habB.2⟩

end MapDirRegs

theorem emitShrinkMapDirRegs_sound {K : Type} [Field K] (S : ShrinkGrid K) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) {mc : ℕ}
    (mapOrder : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) ≃ Fin mc)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    {bound Wmax : ℕ} {halo : List Bool} {prog prog' : List CompactReg}
    (hpref : (step.emitShrinkMapDirRegs S.resolution S.power v mapOrder inReg prog).prog <+: prog')
    (hinAb : ∀ k i, inReg (step.motifAbArc (mapOrder.symm k).motif i) < prog.length ∧
      (runCompactRegs bound halo prog).getD (inReg (step.motifAbArc (mapOrder.symm k).motif i)) 0 =
        N.width (step.motifAbArc (mapOrder.symm k).motif i) ∧
      N.width (step.motifAbArc (mapOrder.symm k).motif i) ≤ Wmax)
    (hinCd : ∀ k, inReg (step.motifCdArc (mapOrder.symm k).motif) < prog.length ∧
      (runCompactRegs bound halo prog).getD (inReg (step.motifCdArc (mapOrder.symm k).motif)) 0 =
        N.width (step.motifCdArc (mapOrder.symm k).motif) ∧
      N.width (step.motifCdArc (mapOrder.symm k).motif) ≤ Wmax)
    (hbd : quarter (2 ^ j) * Wmax + Wmax + S.resolution + 1 ≤ bound) :
    let d := step.emitShrinkMapDirRegs S.resolution S.power v mapOrder inReg prog
    let regs' := runCompactRegs bound halo prog'
    (∀ k, d.demAb k < d.prog.length ∧
      regs'.getD (d.demAb k) 0 =
        term.order.demandAt (step.inputNetwork N).width (mapOrder.symm k).motif .ab) ∧
    (∀ k, d.cop k < d.prog.length ∧
      regs'.getD (d.cop k) 0 =
        gridCopies (term.order.demandAt (step.inputNetwork N).width (mapOrder.symm k).motif)
          S.resolution S.power) ∧
    (∀ k, d.dirAb k < d.prog.length ∧
      regs'.getD (d.dirAb k) 0 = (grid.direction (mapOrder.symm k).motif .ab).val) ∧
    (∀ k, d.dirCd k < d.prog.length ∧
      regs'.getD (d.dirCd k) 0 = (grid.direction (mapOrder.symm k).motif .cd).val) ∧
    (∀ k, regVal bound regs' (d.abOff k) =
      Packing.offset
        (fun i => balancedBlockSize (step.abTape v N term (mapOrder.symm k)).extent
          (3 * quarter (2 ^ j)) i) id
        (term.order.motifOrder.symm (mapOrder.symm k).motif).2) := by
  unfold emitShrinkMapDirRegs at hpref
  extract_lets b r1 r2 ab at hpref
  have hbS := step.emitMotifBatch_sound S N (fun k : Fin mc => (mapOrder.symm k).motif) inReg
    (List.prefix_refl b.prog) hinAb hinCd (by omega)
  have hr1 (k) : RegHolds bound halo r1.2 (r1.1 k)
      (grid.direction (mapOrder.symm k).motif .ab).val := by
    rw [grid.direction_eq, horder]; unfold gridDirection
    exact RegHolds.emitFinRegs_gridDir (fun k => hbS.2.1 k) (fun k => hbS.2.2 k)
      (fun k => by
        have hlt := (grid.direction (mapOrder.symm k).motif .ab).isLt
        rw [grid.direction_eq, horder] at hlt; unfold gridDirection at hlt
        exact (Nat.le_of_lt_succ hlt).trans (by omega)) k
  have hr2 (k) : RegHolds bound halo r2.2 (r2.1 k)
      (grid.direction (mapOrder.symm k).motif .cd).val := by
    rw [grid.direction_eq, horder]; unfold gridDirection
    exact RegHolds.emitFinRegs_gridDir
      (fun k => RegHolds.mono ((step.emitMotifBatch_prefix ..).trans (emitFinRegs_prefix ..))
        ⟨(hinCd k).1, (hinCd k).2.1.trans (step.demandAt_cd_eq N _).symm⟩)
      (fun k => RegHolds.mono (emitFinRegs_prefix ..) (hbS.2.2 k))
      (fun k => by
        have hlt := (grid.direction (mapOrder.symm k).motif .cd).isLt
        rw [grid.direction_eq, horder] at hlt; unfold gridDirection at hlt
        exact (Nat.le_of_lt_succ hlt).trans (by omega)) k
  have hpb2 : b.prog <+: r2.2 := (emitFinRegs_prefix ..).trans (emitFinRegs_prefix ..)
  have habS := step.emitShrinkAbOffRegs_sound N term horder v mapOrder b.abTot hpref
    (fun k => let h := RegHolds.mono hpb2 (hbS.1 k)
      ⟨h.1, h.2, (step.motifBounds S N (mapOrder.symm k).motif
        (fun i => (hinAb k i).2.2) (hinCd k).2.2).total⟩) (by omega)
  have h1ab : r1.2 <+: ab.2 := (emitFinRegs_prefix ..).trans (step.emitShrinkAbOffRegs_prefix ..)
  have hbab : b.prog <+: ab.2 := (emitFinRegs_prefix ..).trans h1ab
  exact ⟨fun k => let h := RegHolds.mono hbab (hbS.2.1 k)
      ⟨h.1, (h.getD hpref).trans (by rw [horder])⟩,
    fun k => let h := RegHolds.mono hbab (hbS.2.2 k)
      ⟨h.1, (h.getD hpref).trans (by rw [horder])⟩,
    fun k => let h := (hr1 k).mono h1ab; ⟨h.1, h.getD hpref⟩,
    fun k => let h := (hr2 k).mono (step.emitShrinkAbOffRegs_prefix ..); ⟨h.1, h.getD hpref⟩,
    habS⟩

/-- Second half of local-map registers: chunk, padded demand, padding width, and supply widths. -/
structure ShrinkMapPadRegs (mc : ℕ) where
  pad : Fin mc → ℕ
  supW : Fin (mc * 8) → ℕ
  prog : List CompactReg

def shrinkMapPadRegCount (mc : ℕ) : ℕ :=
  3 * mc + mc * 8

section MapPadRegs

variable (power : ℕ) (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) {mc : ℕ}
  (mapOrder : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) ≃ Fin mc)
  (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
  (payReg : step.geometry.Motif → Supply → ℕ)
  (zeroR : ℕ) (dirR : ShrinkMapDirRegs mc) (prog : List CompactReg)

/-- Emit `chunk`, `padded`, `pad`, and `supW` (for all 8 supplies of each local map). -/
def emitShrinkMapPadRegs : ShrinkMapPadRegs mc :=
  let r1 := emitFinRegs (fun k : Fin mc =>
    shrinkChunkReg power zeroR (dirR.dirAb k) (dirR.dirCd k) (mapOrder.symm k).party) prog
  let r2 := emitFinRegs (fun k : Fin mc => .mul (dirR.cop k) (r1.1 k)) r1.2
  let r3 := emitFinRegs (fun k : Fin mc =>
    .sub (r2.1 k) (shrinkDemandWReg zeroR (dirR.demAb k)
      (inReg (step.motifCdArc (mapOrder.symm k).motif)) (mapOrder.symm k).party)) r2.2
  let r4 := emitFinRegs (fun ks : Fin (mc * 8) =>
    let p := finProdFinEquiv.symm ks
    .linear (dirR.cop p.1) power (payReg (mapOrder.symm p.1).motif (finSupply p.2))) r3.2
  ⟨r3.1, r4.1, r4.2⟩

theorem emitShrinkMapPadRegs_prefix :
    prog <+: (step.emitShrinkMapPadRegs power v mapOrder inReg payReg zeroR dirR prog).prog :=
  (((emitFinRegs_prefix ..).trans (emitFinRegs_prefix ..)).trans
    (emitFinRegs_prefix ..)).trans (emitFinRegs_prefix ..)

theorem emitShrinkMapPadRegs_length :
    (step.emitShrinkMapPadRegs power v mapOrder inReg payReg zeroR dirR prog).prog.length =
      prog.length + shrinkMapPadRegCount mc := by
  unfold emitShrinkMapPadRegs shrinkMapPadRegCount; simp only [emitFinRegs_length]; ring

theorem emitShrinkMapPadRegs_bounded {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hin : ∀ a, inReg a ≤ M) (hpay : ∀ m e, payReg m e ≤ M) (hzero : zeroR ≤ M)
    (hdemAb : ∀ k, dirR.demAb k ≤ M) (hcop : ∀ k, dirR.cop k ≤ M)
    (hdirAb : ∀ k, dirR.dirAb k ≤ M) (hdirCd : ∀ k, dirR.dirCd k ≤ M)
    (hM : max (prog.length + shrinkMapPadRegCount mc) power ≤ M) :
    let padR := step.emitShrinkMapPadRegs power v mapOrder inReg payReg zeroR dirR prog
    (∀ g ∈ padR.prog, g.Bounded M L B_bits) ∧
    (∀ k, padR.pad k ≤ M) ∧ (∀ ks, padR.supW ks ≤ M) := by
  unfold emitShrinkMapPadRegs; extract_lets r1 r2 r3 r4
  have hl4 : r4.2.length ≤ M :=
    (step.emitShrinkMapPadRegs_length
      power v mapOrder inReg payReg zeroR dirR prog).trans_le (le_of_max_le_left hM)
  obtain ⟨hl3, h4_le⟩ := emitFinRegs_le_of_length_le hl4
  obtain ⟨hl2, h3_le⟩ := emitFinRegs_le_of_length_le hl3
  obtain ⟨hl1, h2_le⟩ := emitFinRegs_le_of_length_le hl2
  obtain ⟨-, h1_le⟩ := emitFinRegs_le_of_length_le hl1
  have hp1 : ∀ g ∈ r1.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp fun k => by
    have hpw := le_of_max_le_right hM
    cases (mapOrder.symm k).party <;>
      simp [shrinkChunkReg, CompactReg.Bounded, hdirAb, hdirCd, hzero, hpw]
  have hp2 : ∀ g ∈ r2.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp1 fun k =>
    ⟨hcop k, h1_le k⟩
  have hp3 : ∀ g ∈ r3.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp2 fun k => by
    refine ⟨h2_le k, ?_⟩
    cases (mapOrder.symm k).party <;> simp [shrinkDemandWReg, hdemAb, hin, hzero]
  have hp4 : ∀ g ∈ r4.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp3 fun ks =>
    ⟨hcop _, le_of_max_le_right hM, hpay _ _⟩
  exact ⟨hp4, h3_le, h4_le⟩

end MapPadRegs

theorem emitShrinkMapPadRegs_sound {K : Type} [Field K] (S : ShrinkGrid K) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (grid : S.SelectedGridTerm (step.inputNetwork N) term)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) {mc : ℕ}
    (mapOrder : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) ≃ Fin mc)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    (payReg : step.geometry.Motif → Supply → ℕ)
    (zeroR : ℕ) (dirR : ShrinkMapDirRegs mc)
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog prog' : List CompactReg}
    (hpref : (step.emitShrinkMapPadRegs S.power v mapOrder inReg payReg zeroR dirR prog).prog <+:
      prog')
    (hzero : zeroR < prog.length ∧ (runCompactRegs bound halo prog).getD zeroR 0 = 0)
    (hdemAb : ∀ k, dirR.demAb k < prog.length ∧
      (runCompactRegs bound halo prog).getD (dirR.demAb k) 0 =
        term.order.demandAt (step.inputNetwork N).width (mapOrder.symm k).motif .ab)
    (hcop : ∀ k, dirR.cop k < prog.length ∧
      (runCompactRegs bound halo prog).getD (dirR.cop k) 0 =
        gridCopies (term.order.demandAt (step.inputNetwork N).width (mapOrder.symm k).motif)
          S.resolution S.power ∧
      gridCopies (term.order.demandAt (step.inputNetwork N).width (mapOrder.symm k).motif)
        S.resolution S.power ≤ quarter (2 ^ j) * Wmax + Wmax + 1)
    (hdirAb : ∀ k, dirR.dirAb k < prog.length ∧
      (runCompactRegs bound halo prog).getD (dirR.dirAb k) 0 =
        (grid.direction (mapOrder.symm k).motif .ab).val)
    (hdirCd : ∀ k, dirR.dirCd k < prog.length ∧
      (runCompactRegs bound halo prog).getD (dirR.dirCd k) 0 =
        (grid.direction (mapOrder.symm k).motif .cd).val)
    (hinCd : ∀ k, inReg (step.motifCdArc (mapOrder.symm k).motif) < prog.length ∧
      (runCompactRegs bound halo prog).getD (inReg (step.motifCdArc (mapOrder.symm k).motif)) 0 =
        N.width (step.motifCdArc (mapOrder.symm k).motif))
    (hpay : ∀ k e, payReg (mapOrder.symm k).motif e < prog.length ∧
      (runCompactRegs bound halo prog).getD (payReg (mapOrder.symm k).motif e) 0 =
        ((grid.choice (mapOrder.symm k).motif).val e).val ∧
      ((grid.choice (mapOrder.symm k).motif).val e).val ≤ WordMax)
    (hbd : (quarter (2 ^ j) * Wmax + Wmax + 1) * ((S.resolution + 1) * (S.power + 1)) + WordMax ≤
      bound) :
    let padR := step.emitShrinkMapPadRegs S.power v mapOrder inReg payReg zeroR dirR prog
    let regs' := runCompactRegs bound halo prog'
    (∀ k, regVal bound regs' (padR.pad k) = step.demandPad N term S grid v (mapOrder.symm k)) ∧
    (∀ k e, regVal bound regs' (padR.supW (finProdFinEquiv (k, supplyFin e))) =
      term.width (mapOrder.symm k).motif e) := by
  have hchunkLe (k) : targetWidth (fun e =>
      S.power * (grid.direction (mapOrder.symm k).motif e).val) (mapOrder.symm k).party ≤
      (S.resolution + 1) * (S.power + 1) := by
    have width (e) := Nat.mul_le_mul (grid.direction (mapOrder.symm k).motif e).isLt.le
      (Nat.le_succ S.power)
    cases (mapOrder.symm k).party <;> simp only [targetWidth, Nat.zero_le, Nat.mul_comm S.power,
      width]
  have hprod := Nat.le_of_add_right_le hbd
  have hpadProdLe (k) := (Nat.mul_le_mul (hcop k).2.2 (hchunkLe k)).trans hprod
  have hsupLe (k e) : term.width (mapOrder.symm k).motif e ≤ bound := by
    rw [grid.width_eq, AdmittedPayload.width]
    have h1 : S.power ≤ (S.resolution + 1) * (S.power + 1) :=
      (Nat.le_succ S.power).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    exact (Nat.add_le_add (Nat.mul_le_mul (hcop k).2.2 h1) (hpay k e).2.2).trans hbd
  unfold emitShrinkMapPadRegs at hpref ⊢
  extract_lets r1 r2 r3 r4 at hpref
  have hr1 (k) : RegHolds bound halo r1.2 (r1.1 k)
      (targetWidth (fun e => S.power * (grid.direction (mapOrder.symm k).motif e).val)
        (mapOrder.symm k).party) :=
    RegHolds.of_emitFinRegs _ _ (fun k _ hrs => by
      have ab := (hrs _ (hdirAb k).1).trans (hdirAb k).2
      have cd := (hrs _ (hdirCd k).1).trans (hdirCd k).2
      have zero := (hrs _ hzero.1).trans hzero.2
      cases (mapOrder.symm k).party <;> simp only [shrinkChunkReg, CompactReg.evalRaw,
        targetWidth, ab, cd, zero, Nat.add_zero, Nat.mul_comm])
      (fun k => (hchunkLe k).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hprod)) k
  have hr2 (k) : RegHolds bound halo r2.2 (r2.1 k) _ :=
    RegHolds.emitFinRegs_mul
      (fun k => RegHolds.mono (emitFinRegs_prefix ..) ⟨(hcop k).1, (hcop k).2.1⟩)
      hr1 hpadProdLe k
  have hp02 : prog <+: r2.2 := (emitFinRegs_prefix ..).trans (emitFinRegs_prefix ..)
  have hdemW (k) : RegHolds bound halo r2.2
      (shrinkDemandWReg zeroR (dirR.demAb k)
        (inReg (step.motifCdArc (mapOrder.symm k).motif)) (mapOrder.symm k).party)
      (targetWidth (term.order.demandAt (step.inputNetwork N).width (mapOrder.symm k).motif)
        (mapOrder.symm k).party) := by
    have ab := RegHolds.mono hp02 (hdemAb k)
    have cd : RegHolds bound halo r2.2 (inReg (step.motifCdArc (mapOrder.symm k).motif))
        (term.order.demandAt (step.inputNetwork N).width (mapOrder.symm k).motif .cd) := by
      rw [horder, step.demandAt_cd_eq N _]; exact RegHolds.mono hp02 (hinCd k)
    have zero := RegHolds.mono hp02 hzero
    cases (mapOrder.symm k).party <;> (first | exact ab | exact cd | exact zero)
  have hr3 (k) : RegHolds bound halo r3.2 (r3.1 k)
      (step.demandPad N term S grid v (mapOrder.symm k)) := by
    unfold demandPad; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact RegHolds.emitFinRegs_sub hr2 hdemW (fun k => (Nat.sub_le _ _).trans (hpadProdLe k)) k
  have hp03 : prog <+: r3.2 := hp02.trans (emitFinRegs_prefix ..)
  have hr4 (ks) : RegHolds bound halo r4.2 (r4.1 ks)
      (term.width (mapOrder.symm (finProdFinEquiv.symm ks).1).motif
        (finSupply (finProdFinEquiv.symm ks).2)) := by
    rw [grid.width_eq, AdmittedPayload.width]
    exact RegHolds.emitFinRegs_linear
      (fun ks => let p := finProdFinEquiv.symm ks
        RegHolds.mono hp03 ⟨(hcop p.1).1, (hcop p.1).2.1⟩)
      (fun ks => let p := finProdFinEquiv.symm ks
        RegHolds.mono hp03 ⟨(hpay p.1 (finSupply p.2)).1, (hpay p.1 (finSupply p.2)).2.1⟩)
      (fun ks => by rw [← AdmittedPayload.width, ← grid.width_eq]; exact hsupLe _ _) ks
  exact ⟨fun k => (hr3 k).regVal ((emitFinRegs_prefix ..).trans hpref),
    fun k e => ((hr4 (finProdFinEquiv (k, supplyFin e))).regVal hpref).trans
      (by rw [Equiv.symm_apply_apply, finSupply_supplyFin])⟩

/-! ### Part 5: Full shrinking leaf compiler -/

/-- Named helper for the compact piece list of one immediate shrinking record at `v`. -/
def shrinkRecPieces (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (O : step.ShrinkOrders v)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    (fib : ShrinkFiberRegs O.ownerCount (2 ^ j))
    (priv : ShrinkPrivRegs O.privCount)
    (outR : ShrinkOutRegs out)
    (dirR : ShrinkMapDirRegs O.mapCount)
    (padR : ShrinkMapPadRegs O.mapCount) : step.Records v → List CompactPiece
  | .inl s => [.recv (outR.recvOff (finSumFinEquiv s)) (outR.outHalfW (finSumFinEquiv s))]
  | .inr (.inl (u, s)) =>
    let o := O.owners u
    let i := finSumFinEquiv s
    [.hid (fib.halfOff (finProdFinEquiv (o, i))) (inReg (step.ownerHalfArc v O.owners o i))]
  | .inr (.inr ⟨⟨_, _, .inl ()⟩, _⟩) => []
  | .inr (.inr ⟨⟨p, m, .inr (.inl ())⟩, owner⟩) =>
    let lm : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) :=
      ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
    let k := O.mapOrder lm
    match hp : lm.party with
    | .a =>
      [.slice (List.ofFn fun i =>
          (O.order (step.canonicalAbHalfKey v lm true (hp.trans abParty_true.symm) i)).val)
        (dirR.abOff k) (dirR.demAb k), .zero (padR.pad k)]
    | .b =>
      [.slice (List.ofFn fun i =>
          (O.order (step.canonicalAbHalfKey v lm false (hp.trans abParty_false.symm) i)).val)
        (dirR.abOff k) (dirR.demAb k), .zero (padR.pad k)]
    | .c =>
      [.slice [(O.order (step.cdHalfKey v lm true (hp.trans cdParty_true.symm))).val]
        fib.zeroR (inReg (step.motifCdArc lm.motif)), .zero (padR.pad k)]
    | .d =>
      [.slice [(O.order (step.cdHalfKey v lm false (hp.trans cdParty_false.symm))).val]
        fib.zeroR (inReg (step.motifCdArc lm.motif)), .zero (padR.pad k)]
    | .m => [.zero (padR.pad k)]
    | .n => [.zero (padR.pad k)]
  | .inr (.inr ⟨⟨p, m, .inr (.inr (.inl e))⟩, owner⟩) =>
    let lm : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) :=
      ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
    if absorbed : firstGroup e.val = step.layout then
      let idx := O.privOrder ⟨lm.fst, step.absorbedArgument v lm e absorbed⟩
      [.hid (priv.privOff idx) (priv.privW idx)]
    else
      let next := cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))
      let k := O.mapOrder lm
      [.slice (List.ofFn fun i : Fin (keptCount (2 ^ j) out step.layout e.val) =>
          (O.order (step.incidentSlotKey v
            (step.geometry.mapPiece next (step.outputNumbering.nodes.symm v) lm e i))).val)
        fib.zeroR (padR.supW (finProdFinEquiv (k, supplyFin e.val)))]
  | .inr (.inr ⟨⟨p, m, .inr (.inr (.inr e))⟩, owner⟩) =>
    let idx := O.privOrder ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩,
      ⟨e.val, e.property.2, congrArg (SixPartyLayout.site step.layout) e.property.1⟩⟩
    [.hid (priv.privOff idx) (priv.privW idx)]

section BuildShrinkOp

variable (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) (O : step.ShrinkOrders v)
  (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
  (payReg : step.geometry.Motif → Supply → ℕ)
  (fib : ShrinkFiberRegs O.ownerCount (2 ^ j)) (priv : ShrinkPrivRegs O.privCount)
  (outR : ShrinkOutRegs out) (dirR : ShrinkMapDirRegs O.mapCount)
  (padR : ShrinkMapPadRegs O.mapCount)

/-- Build the `CompactOp.shrink` from already-emitted register bundles. -/
def buildShrinkOp : CompactOp :=
  let fieldSpecs := List.ofFn fun i : Fin O.count =>
    step.shrinkRecPieces v O inReg fib priv outR dirR padR (O.order.symm i)
  let maps := List.ofFn fun k : Fin O.mapCount =>
    let m := O.mapOrder.symm k
    CompactMapSpec.mk
      (partyIdx m.party)
      (dirR.cop k)
      [dirR.dirAb k, dirR.dirCd k]
      ((O.inc m.party).symm (anchor m.party)).val
      (List.ofFn fun i => (O.order (step.partyKey v m (.inr (.inr (.inl (O.inc m.party i)))))).val)
      (allSupplies.map fun e => payReg m.motif e)
      (O.order (step.partyKey v m (.inr (.inl ())))).val
  let oldOut := List.ofFn fun o : Fin O.ownerCount =>
    List.ofFn fun i : Fin (2 ^ j + 2 ^ j) =>
      CompactPiece.hid (fib.halfOff (finProdFinEquiv (o, i)))
        (inReg (step.ownerHalfArc v O.owners o i))
  .shrink ⟨priv.hiddenR, fieldSpecs, maps, oldOut⟩

theorem buildShrinkOp_bounded {M L : ℕ}
    (hin : ∀ a, inReg a ≤ M) (hpay : ∀ m e, payReg m e ≤ M)
    (hhalfOff : ∀ oi, fib.halfOff oi ≤ M) (hzero : fib.zeroR ≤ M)
    (hprivW : ∀ i, priv.privW i ≤ M) (hprivOff : ∀ i, priv.privOff i ≤ M) (hhidR : priv.hiddenR ≤ M)
    (houtHalfW : ∀ s, outR.outHalfW s ≤ M) (hrecvOff : ∀ s, outR.recvOff s ≤ M)
    (hdemAb : ∀ k, dirR.demAb k ≤ M) (hcop : ∀ k, dirR.cop k ≤ M)
    (hdirAb : ∀ k, dirR.dirAb k ≤ M) (hdirCd : ∀ k, dirR.dirCd k ≤ M)
    (habOff : ∀ k, dirR.abOff k ≤ M)
    (hpad : ∀ k, padR.pad k ≤ M) (hsupW : ∀ ks, padR.supW ks ≤ M)
    (hL_cnt : O.count ≤ L) (hL_own : O.ownerCount ≤ L) (hL_map : O.mapCount ≤ L)
    (hL_inc : ∀ p, O.incCount p ≤ L)
    (hL_deg : 2 ^ j + 2 ^ j ≤ L) (hL_q : quarter (2 ^ j) ≤ L)
    (hL_kept : maxKeptCount j out ≤ L) (hL_8 : 8 ≤ L)
    (hM_cnt : O.count ≤ M) (hM_inc : ∀ p, O.incCount p ≤ M) (hM_6 : 6 ≤ M) :
    (step.buildShrinkOp v O inReg payReg fib priv outR dirR padR).Bounded M L := by
  unfold buildShrinkOp
  dsimp only [CompactOp.Bounded, CompactStageSpec.Bounded, CompactMapSpec.Bounded,
    CompactPiece.Bounded]
  have h1 : 1 ≤ L := by omega
  have h2 : 2 ≤ L := by omega
  have hidx (i : Fin O.count) : i.val ≤ M := i.isLt.le.trans hM_cnt
  simp only [List.length_ofFn, List.forall_mem_ofFn_iff]
  refine ⟨hhidR, hL_cnt, ?_, hL_map, ?_, hL_own, ?_⟩
  · intro i
    rcases O.order.symm i with s | ⟨u, s⟩ | ⟨⟨p, m, tag⟩, owner⟩
    · simp [shrinkRecPieces, h1, hrecvOff, houtHalfW]
    · simp [shrinkRecPieces, h1, hhalfOff, hin]
    · rcases tag with ⟨⟩ | ⟨⟩ | e | e
      · simp [shrinkRecPieces]
      · dsimp only [shrinkRecPieces, Geometry.LocalMap.party]
        cases p <;> simp [h1, h2, hidx, hL_q, habOff, hdemAb, hzero, hin, hpad]
      · have hkept := (keptCount_le_maxKeptCount j out step.layout e.val).trans hL_kept
        by_cases ha : firstGroup e.val = step.layout <;>
          simp [shrinkRecPieces, ha, h1, hidx, hkept, hprivOff, hprivW, hzero, hsupW]
      · simp [shrinkRecPieces, h1, hprivOff, hprivW]
  · intro k
    refine ⟨(partyIdx_le _).trans (by omega), hcop k, by simp [h2], ?_,
      (Fin.isLt _).le.trans (hM_inc _), hL_inc _, fun _ => hidx _,
      by simp [allSupplies]; omega, ?_, hidx _⟩
    · simp [hdirAb, hdirCd]
    · intro c hc; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc; exact hpay _ e
  · exact fun _ => ⟨hL_deg, fun _ => ⟨hhalfOff _, hin _⟩⟩

end BuildShrinkOp

/-- Exact number of register instructions appended by `compileShrinkLeaf`. -/
def shrinkLeafRegCount (oc pc mc j out : ℕ) : ℕ :=
  shrinkFiberRegCount oc j + shrinkPrivRegCount pc + shrinkOutRegCount out +
    shrinkMapDirRegCount mc j + shrinkMapPadRegCount mc

section CompileShrinkLeaf

variable (res power : ℕ) (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
  (O : step.ShrinkOrders v) (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
  (payReg : step.geometry.Motif → Supply → ℕ) (prog : List CompactReg)

/-- Compile a single shrinking leaf at position `v` using input-arc width registers `inReg` and
motif supply-payload registers `payReg`. -/
def compileShrinkLeaf : CompactOp × List CompactReg :=
  let fib := step.emitShrinkFiberRegs v O.owners inReg prog
  let priv := step.emitShrinkPrivRegs res power v O.privOrder inReg payReg fib.fiberW fib.prog
  let outR := step.emitShrinkOutRegs res power v inReg payReg priv.prog
  let dirR := step.emitShrinkMapDirRegs res power v O.mapOrder inReg outR.prog
  let padR := step.emitShrinkMapPadRegs power v O.mapOrder inReg payReg fib.zeroR dirR dirR.prog
  (step.buildShrinkOp v O inReg payReg fib priv outR dirR padR, padR.prog)

theorem compileShrinkLeaf_prefix :
    prog <+: (step.compileShrinkLeaf res power v O inReg payReg prog).2 :=
  ((((step.emitShrinkFiberRegs_prefix ..).trans (step.emitShrinkPrivRegs_prefix ..)).trans
    (step.emitShrinkOutRegs_prefix ..)).trans (step.emitShrinkMapDirRegs_prefix ..)).trans
    (step.emitShrinkMapPadRegs_prefix ..)

theorem compileShrinkLeaf_length :
    (step.compileShrinkLeaf res power v O inReg payReg prog).2.length =
      prog.length + shrinkLeafRegCount O.ownerCount O.privCount O.mapCount j out := by
  unfold compileShrinkLeaf shrinkLeafRegCount; dsimp only
  rw [step.emitShrinkMapPadRegs_length, step.emitShrinkMapDirRegs_length,
    step.emitShrinkOutRegs_length, step.emitShrinkPrivRegs_length, step.emitShrinkFiberRegs_length]
  ring

theorem compileShrinkLeaf_bounded {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hin : ∀ a, inReg a ≤ M) (hpay : ∀ m e, payReg m e ≤ M)
    (hL_fib : O.ownerCount + (2 ^ j + 2 ^ j) ≤ L)
    (hL_priv : O.privCount + 1 ≤ L) (hL_out : out + out ≤ L)
    (hL_q : 3 * quarter (2 ^ j) ≤ L)
    (hL_cnt : O.count ≤ L) (hL_map : O.mapCount ≤ L) (hL_inc : ∀ p, O.incCount p ≤ L)
    (hL_kept : maxKeptCount j out ≤ L) (hL_8 : 8 ≤ L)
    (hM_prog : prog.length + shrinkLeafRegCount O.ownerCount O.privCount O.mapCount j out ≤ M)
    (hM_q : 3 * quarter (2 ^ j) ≤ M) (hM_kept : maxKeptCount j out ≤ M)
    (hM_pr : power * res ≤ M) (hM_p : power ≤ M)
    (hM_cnt : O.count ≤ M) (hM_inc : ∀ p, O.incCount p ≤ M) (hM_6 : 6 ≤ M) :
    (∀ g ∈ (step.compileShrinkLeaf res power v O inReg payReg prog).2, g.Bounded M L B_bits) ∧
      (step.compileShrinkLeaf res power v O inReg payReg prog).1.Bounded M L := by
  unfold compileShrinkLeaf; extract_lets fib priv outR dirR padR
  have finalLength : padR.prog.length ≤ M :=
    (step.compileShrinkLeaf_length res power v O inReg payReg prog).trans_le hM_prog
  have padCap : dirR.prog.length + shrinkMapPadRegCount O.mapCount ≤ M :=
    (step.emitShrinkMapPadRegs_length ..).symm.trans_le finalLength
  have dirCap : outR.prog.length + shrinkMapDirRegCount O.mapCount j ≤ M :=
    (step.emitShrinkMapDirRegs_length ..).symm.trans_le (Nat.le_of_add_right_le padCap)
  have outCap : priv.prog.length + shrinkOutRegCount out ≤ M :=
    (step.emitShrinkOutRegs_length ..).symm.trans_le (Nat.le_of_add_right_le dirCap)
  have privCap : fib.prog.length + shrinkPrivRegCount O.privCount ≤ M :=
    (step.emitShrinkPrivRegs_length ..).symm.trans_le (Nat.le_of_add_right_le outCap)
  have fibCap : prog.length + shrinkFiberRegCount O.ownerCount j ≤ M :=
    (step.emitShrinkFiberRegs_length ..).symm.trans_le (Nat.le_of_add_right_le privCap)
  have quarterLen := (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans hL_q
  have pairLen := (by decide : 2 ≤ 8).trans hL_8
  have grid := max_le hM_pr hM_p
  obtain ⟨fibRegs, fiberW, halfOff, zero⟩ :=
    step.emitShrinkFiberRegs_bounded v O.owners inReg prog hp hin hL_fib fibCap
  obtain ⟨privRegs, privW, privOff, hidden⟩ :=
    step.emitShrinkPrivRegs_bounded res power v O.privOrder inReg payReg fib.fiberW
      fib.prog fibRegs hin hpay fiberW (max_le quarterLen (max_le hL_priv pairLen))
      (max_le privCap (max_le hM_q grid))
  obtain ⟨outRegs, outHalfW, recvOff⟩ :=
    step.emitShrinkOutRegs_bounded res power v inReg payReg priv.prog privRegs hin hpay
      (max_le quarterLen (max_le hL_out pairLen))
      (max_le outCap (max_le hM_q (max_le hM_kept grid)))
  obtain ⟨dirRegs, demAb, copies, dirAb, dirCd, abOff⟩ :=
    step.emitShrinkMapDirRegs_bounded res power v O.mapOrder inReg outR.prog outRegs hin
      (max_le hL_q pairLen) (max_le dirCap (max_le hM_q grid))
  obtain ⟨padRegs, pad, supW⟩ :=
    step.emitShrinkMapPadRegs_bounded power v O.mapOrder inReg payReg fib.zeroR dirR dirR.prog
      dirRegs hin hpay zero demAb copies dirAb dirCd (max_le padCap hM_p)
  exact ⟨padRegs, step.buildShrinkOp_bounded v O inReg payReg fib priv outR dirR padR
    hin hpay halfOff zero privW privOff hidden outHalfW recvOff demAb copies dirAb dirCd abOff
    pad supW hL_cnt (Nat.le_of_add_right_le hL_fib) hL_map hL_inc (Nat.le_of_add_left_le hL_fib)
    quarterLen hL_kept hL_8 hM_cnt hM_inc hM_6⟩

end CompileShrinkLeaf

/-- **Exact soundness of `compileShrinkLeaf`**: on any register extension `prog'` whose input-arc
widths on `step.HaloDart` and motif payloads at motifs with a site at `v` match `(N, term, grid)`,
materializing the emitted `CompactOp.shrink` under `numberedCatalog label T`
yields the exact recipe of `step.shrinkData` under `laneOrders canonicalOrders`. -/
theorem compileShrinkLeaf_sound {K D : Type} [Field K] [Fintype D]
    {num : ℕ} {scalar : Fin num → K}
    (label : K → ℕ) (hlabel : ∀ i, label (scalar i) = i.val)
    (T : BlockTables K D) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (horder : term.order = relativeBundleOrder step.geometry)
    (grid : T.grid.SelectedGridTerm (step.inputNetwork N) term)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (bank : (step.preparedTerm N term T.grid grid).ScalarBank v scalar)
    (inReg : Arc n (2 ^ j) (shrinkBits j r) → ℕ)
    (payReg : step.geometry.Motif → Supply → ℕ)
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog prog' : List CompactReg}
    (hpref : (step.compileShrinkLeaf T.grid.resolution T.grid.power v
      ((laneOrders canonicalOrders).shrink step v) inReg payReg prog).2 <+: prog')
    (hin : ∀ a, step.HaloDart (relativeBundleOrder step.geometry) v
        (step.inputNumbering.edges a) →
      inReg a < prog.length ∧
      (runCompactRegs bound halo prog).getD (inReg a) 0 = N.width a ∧ N.width a ≤ Wmax)
    (hpay : ∀ m s, step.geometry.roleSite step.layout m s = step.outputNumbering.nodes.symm v →
      ∀ e, payReg m e < prog.length ∧
        (runCompactRegs bound halo prog).getD (payReg m e) 0 = ((grid.choice m).val e).val ∧
        ((grid.choice m).val e).val ≤ WordMax)
    (hbd :
      let O := (laneOrders canonicalOrders).shrink step v
      (O.ownerCount * (2 ^ j + 2 ^ j) + O.privCount + out + out + 2) *
        ((quarter (2 ^ j) * Wmax + Wmax + 1) * ((T.grid.resolution + 1) * (T.grid.power + 1)) +
          WordMax) ≤ bound) :
    let O := (laneOrders canonicalOrders).shrink step v
    ((step.compileShrinkLeaf T.grid.resolution T.grid.power v O inReg payReg prog).1.materialize
        (numberedCatalog label T) bound (runCompactRegs bound halo prog')).Yields
      (runCompactRegs bound halo prog')
      (step.shrinkData N term T.grid grid v O bank).recipe := by
  let O := (laneOrders canonicalOrders).shrink step v
  let regs' := runCompactRegs bound halo prog'
  dsimp only at hbd
  change (O.ownerCount * (2 ^ j + 2 ^ j) + O.privCount + out + out + 2) * _ ≤ bound at hbd
  set U := (quarter (2 ^ j) * Wmax + Wmax + 1) * ((T.grid.resolution + 1) * (T.grid.power + 1)) +
    WordMax
  set U0 := (quarter (2 ^ j) * Wmax + Wmax + 1) * (T.grid.power + 1) + WordMax
  have hU0_U : U0 ≤ U := Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) _
  have hU_bd : U ≤ bound := (Nat.le_mul_of_pos_left U (by omega)).trans hbd
  have hdir_bd : quarter (2 ^ j) * Wmax + Wmax + T.grid.resolution + 1 ≤ bound :=
    ((by rw [Nat.mul_succ, Nat.succ_mul]; omega : _ ≤
        (quarter (2 ^ j) * Wmax + Wmax + 1) * (T.grid.resolution + 1)).trans
      ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans
        (Nat.le_add_right ..))).trans hU_bd
  have hpriv_bd : O.ownerCount * ((2 ^ j + 2 ^ j) * Wmax) + (O.privCount + 1) * U0 ≤ bound := by
    rw [← Nat.mul_assoc]
    have hW_U : Wmax ≤ U :=
      (Nat.le_add_left ..).trans ((Nat.le_succ _).trans
        ((Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))).trans
          (Nat.le_add_right ..)))
    have h := Nat.add_le_add (Nat.mul_le_mul_left (O.ownerCount * (2 ^ j + 2 ^ j)) hW_U)
      (Nat.mul_le_mul_left (O.privCount + 1) hU0_U)
    rw [← Nat.add_mul] at h
    exact h.trans ((Nat.mul_le_mul_right U (by omega)).trans hbd)
  have hfib_bd := (Nat.le_add_right ..).trans hpriv_bd
  have hout_bd : (out + out + 1) * U0 ≤ bound := (Nat.mul_le_mul (by omega) hU0_U).trans hbd
  unfold compileShrinkLeaf buildShrinkOp at hpref ⊢
  extract_lets fib priv outR dirR padR at hpref; dsimp only
  have hp_0f : prog <+: fib.prog := step.emitShrinkFiberRegs_prefix ..
  have hp_fp : fib.prog <+: priv.prog := step.emitShrinkPrivRegs_prefix ..
  have hp_po : priv.prog <+: outR.prog := step.emitShrinkOutRegs_prefix ..
  have hp_od : outR.prog <+: dirR.prog := step.emitShrinkMapDirRegs_prefix ..
  have hdir' : dirR.prog <+: prog' := (step.emitShrinkMapPadRegs_prefix ..).trans hpref
  have hout' : outR.prog <+: prog' := hp_od.trans hdir'
  have hpriv' : priv.prog <+: prog' := hp_po.trans hout'
  have hfib' : fib.prog <+: prog' := hp_fp.trans hpriv'
  have h0' : prog <+: prog' := hp_0f.trans hfib'
  have half (o i) := hin _ (step.haloDart_ownerHalfArc v O.owners o i)
  obtain ⟨hfibIdx, hfibVal, hzeroIdx, hzeroVal, _, _⟩ :=
    step.emitShrinkFiberRegs_sound N v O.owners inReg (List.prefix_refl fib.prog) half hfib_bd
  obtain ⟨_, _, _, _, hzero, hhalfOff⟩ :=
    step.emitShrinkFiberRegs_sound N v O.owners inReg hfib' half hfib_bd
  change regVal bound regs' fib.zeroR = 0 at hzero
  obtain ⟨hprivW, hprivOff, hhidden⟩ :=
    step.emitShrinkPrivRegs_sound T.grid N term horder grid v O.owners O.privOrder
      inReg payReg fib.fiberW hpriv'
      ⟨hfibIdx, hfibVal, (step.fiberWidth_bounds N v O.owners (fun o i => (half o i).2.2)).2⟩
      (fun i k => bounded_register_of_prefix hp_0f (hin _ (Or.inr ⟨_, _,
        (O.privOrder.symm i).1.property, step.demandDart_motifAbArc _ k⟩)))
      (fun i => bounded_register_of_prefix hp_0f (hin _ (Or.inr ⟨_, _,
        (O.privOrder.symm i).1.property, step.demandDart_motifCdArc _⟩)))
      (fun i => bounded_register_of_prefix hp_0f (hpay _ _ (O.privOrder.symm i).1.property _))
      hpriv_bd
  have hp_0p := hp_0f.trans hp_fp
  obtain ⟨houtHalf, hrecv⟩ :=
    step.emitShrinkOutRegs_sound T.grid N term horder grid v inReg payReg hout'
      (fun a ha => bounded_register_of_prefix hp_0p (hin a ha))
      (fun m s hs e => bounded_register_of_prefix hp_0p (hpay m s hs e)) hout_bd
  have hp_0o : prog <+: outR.prog := hp_0p.trans hp_po
  have mapAb (k : Fin O.mapCount) (i) :=
    hin _ (Or.inr ⟨_, _, (O.mapOrder.symm k).roleSite_eq, step.demandDart_motifAbArc _ i⟩)
  have mapCd (k : Fin O.mapCount) :=
    hin _ (Or.inr ⟨_, _, (O.mapOrder.symm k).roleSite_eq, step.demandDart_motifCdArc _⟩)
  obtain ⟨hdem₀, hcop₀, hdirAb₀, hdirCd₀, habOff⟩ :=
    step.emitShrinkMapDirRegs_sound T.grid N term horder grid v O.mapOrder inReg
      (List.prefix_refl dirR.prog)
      (fun k i => bounded_register_of_prefix hp_0o (mapAb k i))
      (fun k => bounded_register_of_prefix hp_0o (mapCd k)) hdir_bd
  obtain ⟨_, _, _, _, habOff'⟩ :=
    step.emitShrinkMapDirRegs_sound T.grid N term horder grid v O.mapOrder inReg hdir'
      (fun k i => bounded_register_of_prefix hp_0o (mapAb k i))
      (fun k => bounded_register_of_prefix hp_0o (mapCd k)) hdir_bd
  have hp_fd : fib.prog <+: dirR.prog := (hp_fp.trans hp_po).trans hp_od
  have hp_0d : prog <+: dirR.prog := hp_0f.trans hp_fd
  obtain ⟨hpad, hsupW⟩ :=
    step.emitShrinkMapPadRegs_sound T.grid N term horder grid v O.mapOrder inReg payReg
      fib.zeroR dirR hpref (RegHolds.mono hp_fd ⟨hzeroIdx, hzeroVal⟩) hdem₀
      (fun k => ⟨(hcop₀ k).1, (hcop₀ k).2, by
        rw [horder]; exact (step.motifBounds T.grid N (O.mapOrder.symm k).motif
          (fun i => (mapAb k i).2.2) (mapCd k).2.2).copies⟩) hdirAb₀ hdirCd₀
      (fun k => RegHolds.mono hp_0d ⟨(mapCd k).1, (mapCd k).2.1⟩)
      (fun k e => bounded_register_of_prefix hp_0d (hpay _ _ (O.mapOrder.symm k).roleSite_eq e))
      hU_bd
  have hhalf (o i) :
      (CompactPiece.hid (fib.halfOff (finProdFinEquiv (o, i)))
        (inReg (step.ownerHalfArc v O.owners o i))).materialize bound regs' =
      Piece.hid (step.halfOffset N v O.owners o i) (step.halfWidth N v O.owners o i) :=
    congrArg₂ Piece.hid (hhalfOff o i)
      ((regVal_runCompactRegs_of_prefix h0' (half o i).1 (half o i).2.1).trans
        (step.width_ownerHalfArc N v O.owners o i))
  have hcd_val (k) : regVal bound regs' (inReg (step.motifCdArc (O.mapOrder.symm k).motif)) =
      term.order.demandAt (step.inputNetwork N).width (O.mapOrder.symm k).motif .cd := by
    rw [horder, step.demandAt_cd_eq N _]
    exact regVal_runCompactRegs_of_prefix h0' (mapCd k).1 (mapCd k).2.1
  intro stack
  change (CompactStageSpec.materialize (numberedCatalog label T) bound regs' _).recipe :: stack =
    (step.shrinkData N term T.grid grid v O bank).recipe :: stack
  congr 2; dsimp only [CompactStageSpec.materialize, shrinkData]
  change regVal bound regs' priv.hiddenR =
    step.fiberWidth N v O.owners + step.privateWidth N term v O.privOrder at hhidden
  congr 1
  · unfold shrinkFields; rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    suffices ∀ item : step.Records v,
        (step.shrinkRecPieces v O inReg fib priv outR dirR padR item).map
          (CompactPiece.materialize bound regs') =
        step.recordPieces N term T.grid grid v O item from
      this (O.order.symm i)
    intro item
    match item with
    | .inl _ =>
      exact congrArg (fun x => [x]) (congrArg₂ Piece.recv (hrecv _) (houtHalf _))
    | .inr (.inl _) => exact congrArg (fun x => [x]) (hhalf _ _)
    | .inr (.inr ⟨⟨_, _, .inl ()⟩, _⟩) => rfl
    | .inr (.inr ⟨⟨p, m, .inr (.inl ())⟩, owner⟩) =>
      let lm : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) :=
        ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
      have hoff : regVal bound regs' (dirR.abOff (O.mapOrder lm)) = _ := habOff' (O.mapOrder lm)
      have hdemAb : regVal bound regs' (dirR.demAb (O.mapOrder lm)) = _ :=
        RegHolds.regVal hdir' (hdem₀ (O.mapOrder lm))
      have hdemCd := hcd_val (O.mapOrder lm)
      have hpad_lm : regVal bound regs' (padR.pad (O.mapOrder lm)) = _ := hpad (O.mapOrder lm)
      rw [Equiv.symm_apply_apply] at hoff hdemAb hdemCd hpad_lm
      dsimp only [lm] at hoff hdemAb hdemCd hpad_lm
      dsimp only [shrinkRecPieces, recordPieces, demandPieces, LocalMap.party]
      cases p <;>
        simp only [abPieces, cdPieces, List.map_cons, List.map_nil, CompactPiece.materialize,
          targetWidth, LocalMap.party, step.canonicalAbHalfKey_eq N term horder,
          hoff, hdemAb, hzero, hdemCd, hpad_lm]
    | .inr (.inr ⟨⟨p, m, .inr (.inr (.inl e))⟩, owner⟩) =>
      set lm : step.geometry.LocalMap step.layout (step.outputNumbering.nodes.symm v) :=
        ⟨⟨(m, SixPartyLayout.site step.layout p), owner⟩, ⟨p, rfl⟩⟩
      dsimp only [shrinkRecPieces, recordPieces, supplyPieces]
      by_cases habs : firstGroup e.val = step.layout
      · simp only [habs, ↓reduceDIte, List.map_cons, List.map_nil, CompactPiece.materialize,
          privPiece]
        exact congrArg (fun x => [x]) (congrArg₂ Piece.hid (hprivOff _) (hprivW _))
      · simp only [habs, ↓reduceDIte, List.map_cons, List.map_nil, CompactPiece.materialize]
        have hsw := hsupW (O.mapOrder lm) e.val
        rw [Equiv.symm_apply_apply] at hsw; rw [hzero, hsw]
    | .inr (.inr ⟨⟨_, _, .inr (.inr (.inr _))⟩, _⟩) =>
      exact congrArg (fun x => [x]) (congrArg₂ Piece.hid (hprivOff _) (hprivW _))
  · rw [List.map_ofFn]; refine congrArg List.ofFn (funext fun k => ?_)
    refine compactMapSpec_materialize_eq label hlabel T step N term grid v
      bank (O.mapOrder.symm k) bound regs' _
      rfl (RegHolds.regVal hdir' (hcop₀ k)) ?_ rfl rfl rfl ?_
    · simp only [List.map_cons, List.map_nil]
      rw [RegHolds.getD hdir' (hdirAb₀ k), RegHolds.getD hdir' (hdirCd₀ k)]
    · refine ⟨by simp, fun i hi => ?_⟩
      have hlen : i < (allSupplies.map fun e => payReg (O.mapOrder.symm k).motif e).length := by
        simpa using hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
        List.getElem_map]
      have hp := hpay (O.mapOrder.symm k).motif _ (O.mapOrder.symm k).roleSite_eq allSupplies[i]
      exact regVal_runCompactRegs_of_prefix h0' hp.1 hp.2.1
  · simp only [List.map_ofFn, Function.comp_def, halfPiece, Equiv.apply_symm_apply]
    exact congrArg List.ofFn (funext fun o => congrArg List.ofFn (funext (hhalf o)))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
