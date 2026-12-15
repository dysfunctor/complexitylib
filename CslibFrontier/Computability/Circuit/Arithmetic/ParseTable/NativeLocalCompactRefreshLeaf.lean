/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/
-- upstream: candidate
module

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalCompactBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRefreshCongr
import Mathlib.Data.List.GetD

/-!
# Compact Refresh Leaf Emitter

This module compiles a single refresh leaf (`RefreshNumbering.refreshData`) into a
`CompactOp.refresh` plus register instructions in a `CompactHead` program, proving prefix
preservation, exact register count, uniform `(M, L, B)` bounds, and exact materialization
soundness under `numberedCatalog label T` and `laneOrders canonicalOrders`.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open Cslib.Circuits.Frontier
open Cslib.Circuits.Frontier.ShrinkPacking
open Cslib.Circuits.Frontier.ShrinkPacking.Recipe
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open SixPartyLayout NativeShrinkLookupBatch BlockTables PlacementTable.NativeBlock PortRefresh
  RotationMap RefreshNumbering

/-- Pure geometric incoming-bundle side at a refresh vertex, definitionally equal to
`RefreshNumbering.incSide L_lvl N ports hn nl slots v` for any network `N`. -/
def refreshIncSide {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (v : Fin (n * 2 ^ p) × BitString r) : Fin d₀ ⊕ Fin d₀ :=
  let outNum := output L_lvl ports hn nl slots
  let next := L_lvl.refresh ports hn nl slots
  let ((_, port), _) := next.route (outNum.edges ((base L_lvl).symm (outNum.nodes.symm v), .inl ()))
  .inr port

/-! ### Part 1: Hidden-wire registers -/

/-- Hidden-wire register bundle emitted at the start of a refresh leaf. -/
structure RefreshHidRegs (p : ℕ) where
  outSum : ℕ
  inSum : ℕ
  hiddenR : ℕ
  zeroR : ℕ
  outOff : Fin (2 ^ p) → ℕ
  inOff : Fin (2 ^ p) → ℕ
  prog : List CompactReg

/-- Emit the hidden-wire totals, zero register, and half-wire offsets for a refresh vertex `v`. -/
def emitRefreshHidRegs {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (prog : List CompactReg) : RefreshHidRegs p :=
  let outNum := output L_lvl ports hn nl slots
  let here := outNum.nodes.symm v
  let outHalfW : Fin (2 ^ p) → ℕ :=
    fun k => midReg ((input L_lvl).edges.symm ((here.1, k), here.2))
  let inHalfW : Fin (2 ^ p) → ℕ := fun k =>
    let e := (base L_lvl).symm (here.1, k)
    midReg ((input L_lvl).edges.symm (e, (arrival L_lvl e).symm here.2))
  let r1 := emitReg prog (.sum (List.ofFn outHalfW))
  let r2 := emitReg r1.2 (.sum (List.ofFn inHalfW))
  let r3 := emitReg r2.2 (.sum [r1.1, r2.1])
  let r0 := emitReg r3.2 (.const 0)
  let r4 := emitFinRegs
    (fun k : Fin (2 ^ p) =>
      .sum (List.ofFn fun k' : Fin k.val => outHalfW (Fin.castLE k.isLt.le k'))) r0.2
  let r5 := emitFinRegs
    (fun k : Fin (2 ^ p) =>
      .sum (r1.1 :: List.ofFn fun k' : Fin k.val => inHalfW (Fin.castLE k.isLt.le k'))) r4.2
  ⟨r1.1, r2.1, r3.1, r0.1, r4.1, r5.1, r5.2⟩

def refreshHidRegCount (p : ℕ) : ℕ :=
  4 + 2 ^ p + 2 ^ p

theorem emitRefreshHidRegs_prefix {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (v : Fin (n * 2 ^ p) × BitString r) (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (prog : List CompactReg) :
    prog <+: (emitRefreshHidRegs L_lvl ports hn nl slots v midReg prog).prog := by
  unfold emitRefreshHidRegs
  exact (((((emitReg_prefix ..).trans (emitReg_prefix ..)).trans
    (emitReg_prefix ..)).trans (emitReg_prefix ..)).trans
    (emitFinRegs_prefix ..)).trans (emitFinRegs_prefix ..)

theorem emitRefreshHidRegs_length {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (v : Fin (n * 2 ^ p) × BitString r) (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (prog : List CompactReg) :
    (emitRefreshHidRegs L_lvl ports hn nl slots v midReg prog).prog.length =
      prog.length + refreshHidRegCount p := by
  unfold emitRefreshHidRegs refreshHidRegCount
  simp only [emitFinRegs_length, emitReg, List.length_append, List.length_singleton]
  ring

theorem emitRefreshHidRegs_bounded {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (v : Fin (n * 2 ^ p) × BitString r) (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (prog : List CompactReg) {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hmid : ∀ a, midReg a ≤ M)
    (hL : max (2 ^ p + 1) 2 ≤ L)
    (hM : prog.length + refreshHidRegCount p ≤ M) :
    let h := emitRefreshHidRegs L_lvl ports hn nl slots v midReg prog
    (∀ g ∈ h.prog, g.Bounded M L B_bits) ∧
    h.hiddenR ≤ M ∧ h.zeroR ≤ M ∧ (∀ k, h.outOff k ≤ M) ∧ (∀ k, h.inOff k ≤ M) := by
  unfold emitRefreshHidRegs
  extract_lets outNum here outHalfW inHalfW r1 r2 r3 r0 r4 r5
  have hl5 : r5.2.length ≤ M :=
    (emitRefreshHidRegs_length L_lvl ports hn nl slots v midReg prog).trans_le hM
  obtain ⟨hl4, h5_le⟩ := emitFinRegs_le_of_length_le hl5
  obtain ⟨hl0, h4_le⟩ := emitFinRegs_le_of_length_le hl4
  have h0_le : r3.2.length ≤ M := (emitReg_prefix ..).length_le.trans hl0
  have h3_le : r2.2.length ≤ M := (emitReg_prefix ..).length_le.trans h0_le
  have h2_le : r1.2.length ≤ M := (emitReg_prefix ..).length_le.trans h3_le
  have h1_le : prog.length ≤ M := (emitReg_prefix ..).length_le.trans h2_le
  obtain ⟨entries, pair⟩ := max_le_iff.mp hL
  have halves := Nat.le_of_succ_le entries
  have hp1 : ∀ g ∈ r1.2, g.Bounded M L B_bits := emitReg_bounded hp
    ⟨by simpa using halves, List.forall_mem_ofFn_iff.mpr fun _ => hmid _⟩
  have hp2 : ∀ g ∈ r2.2, g.Bounded M L B_bits := emitReg_bounded hp1
    ⟨by simpa using halves, List.forall_mem_ofFn_iff.mpr fun _ => hmid _⟩
  have hp3 : ∀ g ∈ r3.2, g.Bounded M L B_bits := emitReg_bounded hp2
    ⟨pair, List.forall_mem_cons.mpr ⟨h1_le, List.forall_mem_singleton.mpr h2_le⟩⟩
  have hp0 : ∀ g ∈ r0.2, g.Bounded M L B_bits := emitReg_bounded hp3 (Nat.zero_le _)
  have hp4 : ∀ g ∈ r4.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp0 fun k =>
    ⟨by simpa using k.isLt.le.trans halves, List.forall_mem_ofFn_iff.mpr fun _ => hmid _⟩
  have hp5 : ∀ g ∈ r5.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp4 fun k =>
    ⟨by simpa using k.isLt.trans_le halves, List.forall_mem_cons.mpr
      ⟨h1_le, List.forall_mem_ofFn_iff.mpr fun _ => hmid _⟩⟩
  exact ⟨hp5, h3_le, h0_le, h4_le, h5_le⟩

/-! ### Part 2: Received-wire and template registers -/

/-- Received-wire and refresh-template register bundle emitted after `emitRefreshHidRegs`. -/
structure RefreshRecvRegs (p d₀ : ℕ) where
  copiesR : ℕ
  dirRegs : Fin (tieEnum p).length → ℕ
  restoredW : Fin (d₀ + d₀) → ℕ
  recvOff : Fin (d₀ + d₀) → ℕ
  outTieOff : Fin (2 ^ p) → ℕ
  incTieOff : Fin (2 ^ p) → ℕ
  prog : List CompactReg

/-- Single register instruction computing the restored width of oriented half-wire `s` at `v`. -/
def refreshRestoredReg {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (power copiesR : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ)
    (s : Fin (d₀ + d₀)) : CompactReg :=
  let outNum := output L_lvl ports hn nl slots
  let next := L_lvl.refresh ports hn nl slots
  match outNum.edges.symm (next.halfArc v (finSumFinEquiv.symm s)) with
  | (vp, .inl ()) =>
    .sum (List.ofFn fun k : Fin (2 ^ p) => midReg ((input L_lvl).edges.symm (vp, k)))
  | ((_, pIdx), .inr (.inl dir)) => .linear copiesR power (refWordReg pIdx dir)
  | (_, .inr (.inr _)) => .const 0

/-- Emit the template copies/directions, restored half-wire widths/offsets, and tie offsets. -/
def emitRefreshRecvRegs {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) : RefreshRecvRegs p d₀ :=
  let outNum := output L_lvl ports hn nl slots
  let here := outNum.nodes.symm v
  let r6 := emitRegionCopies L_lvl res power here.1 midReg prog
  let r7 := emitFinRegs
    (fun idx : Fin (tieEnum p).length =>
      .gridDir (midReg (planTieArc L_lvl here.1 ((tieEnum p)[idx]))) r6.1 power) r6.2
  let r8 := emitFinRegs
    (refreshRestoredReg L_lvl ports hn nl slots power r6.1 v midReg refWordReg) r7.2
  let r9 := emitFinRegs
    (fun s : Fin (d₀ + d₀) =>
      .sum (List.ofFn fun i : Fin s.val => r8.1 (Fin.castLE s.isLt.le i))) r8.2
  let r10 := emitFinRegs
    (fun j : Fin (2 ^ p) =>
      .sum (r9.1 (finSumFinEquiv (outSide L_lvl ports hn nl slots v)) ::
        List.ofFn fun j' : Fin j.val =>
          midReg ((input L_lvl).edges.symm (here, Fin.castLE j.isLt.le j')))) r9.2
  let r11 := emitFinRegs
    (fun j : Fin (2 ^ p) =>
      let idx := (arrival L_lvl ((base L_lvl).symm here)).symm j
      .sum (r9.1 (finSumFinEquiv (refreshIncSide L_lvl ports hn nl slots v)) ::
        List.ofFn fun j' : Fin idx.val =>
          midReg ((input L_lvl).edges.symm ((base L_lvl).symm here, Fin.castLE idx.isLt.le j'))))
    r10.2
  ⟨r6.1, r7.1, r8.1, r9.1, r10.1, r11.1, r11.2⟩

def refreshRecvRegCount (p d₀ : ℕ) : ℕ :=
  1 + (tieEnum p).length + (d₀ + d₀) + (d₀ + d₀) + 2 ^ p + 2 ^ p

theorem emitRefreshRecvRegs_prefix {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) :
    prog <+: (emitRefreshRecvRegs L_lvl ports hn nl slots res power v midReg
      refWordReg prog).prog := by
  unfold emitRefreshRecvRegs emitRegionCopies
  exact (((((emitReg_prefix ..).trans (emitFinRegs_prefix ..)).trans
    (emitFinRegs_prefix ..)).trans (emitFinRegs_prefix ..)).trans
    (emitFinRegs_prefix ..)).trans (emitFinRegs_prefix ..)

theorem emitRefreshRecvRegs_length {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) :
    (emitRefreshRecvRegs L_lvl ports hn nl slots res power v midReg refWordReg prog).prog.length =
      prog.length + refreshRecvRegCount p d₀ := by
  unfold emitRefreshRecvRegs emitRegionCopies refreshRecvRegCount
  simp only [emitFinRegs_length, emitReg, List.length_append, List.length_singleton]
  ring

theorem emitRefreshRecvRegs_bounded {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hmid : ∀ a, midReg a ≤ M) (href : ∀ k d, refWordReg k d ≤ M)
    (hL : max (2 ^ p + 1) (max (d₀ + d₀) (tieEnum p).length) ≤ L)
    (hM : max (prog.length + refreshRecvRegCount p d₀) (max (res * power) power) ≤ M) :
    let rcv := emitRefreshRecvRegs L_lvl ports hn nl slots res power v midReg refWordReg prog
    (∀ g ∈ rcv.prog, g.Bounded M L B_bits) ∧
    rcv.copiesR ≤ M ∧ (∀ i, rcv.dirRegs i ≤ M) ∧
    (∀ s, rcv.restoredW s ≤ M) ∧ (∀ s, rcv.recvOff s ≤ M) ∧
    (∀ j, rcv.outTieOff j ≤ M) ∧ (∀ j, rcv.incTieOff j ≤ M) := by
  unfold emitRefreshRecvRegs
  extract_lets outNum here r6 r7 r8 r9 r10 r11
  have hl11 : r11.2.length ≤ M :=
    (emitRefreshRecvRegs_length L_lvl ports hn nl slots res power
      v midReg refWordReg prog).trans_le (le_of_max_le_left hM)
  obtain ⟨hl10, h11_le⟩ := emitFinRegs_le_of_length_le hl11
  obtain ⟨hl9, h10_le⟩ := emitFinRegs_le_of_length_le hl10
  obtain ⟨hl8, h9_le⟩ := emitFinRegs_le_of_length_le hl9
  obtain ⟨hl7, h8_le⟩ := emitFinRegs_le_of_length_le hl8
  obtain ⟨hl6, h7_le⟩ := emitFinRegs_le_of_length_le hl7
  have h6_le : prog.length ≤ M := (emitReg_prefix ..).length_le.trans hl6
  simp only [max_le_iff] at hL hM
  obtain ⟨entries, wires, dirs⟩ := hL
  obtain ⟨_, copies, exponent⟩ := hM
  have halves := Nat.le_of_succ_le entries
  have hp6 : ∀ g ∈ r6.2, g.Bounded M L B_bits :=
    emitRegionCopies_bounded L_lvl res power here.1 midReg prog hp hmid dirs copies
  have hp7 : ∀ g ∈ r7.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp6 fun _ =>
    ⟨hmid _, h6_le, exponent⟩
  have hp8 : ∀ g ∈ r8.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp7 fun s => by
    unfold refreshRestoredReg
    dsimp only
    cases (output L_lvl ports hn nl slots).edges.symm
        ((L_lvl.refresh ports hn nl slots).halfArc v (finSumFinEquiv.symm s)) with
    | mk vp sl =>
      rcases sl with ⟨⟩ | dir | pad
      · exact ⟨by simpa using halves, by simp [hmid]⟩
      · exact ⟨h6_le, exponent, href _ _⟩
      · exact Nat.zero_le _
  have hp9 : ∀ g ∈ r9.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp8 fun s =>
    ⟨by simpa using s.isLt.le.trans wires, List.forall_mem_ofFn_iff.mpr fun _ => h8_le _⟩
  have tie (j : Fin (2 ^ p)) (s : Fin (d₀ + d₀)) (a : Fin j.val → Arc n (2 ^ p) (p + r)) :
      (CompactReg.sum (r9.1 s :: List.ofFn fun i => midReg (a i))).Bounded M L B_bits :=
    ⟨by simpa using j.isLt.trans_le halves, List.forall_mem_cons.mpr
      ⟨h9_le _, List.forall_mem_ofFn_iff.mpr fun _ => hmid _⟩⟩
  have hp10 : ∀ g ∈ r10.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp9 fun j =>
    tie j _ _
  have hp11 : ∀ g ∈ r11.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp10 fun j =>
    tie ((arrival L_lvl ((base L_lvl).symm here)).symm j) _ _
  exact ⟨hp11, h6_le, h7_le, h8_le, h9_le, h10_le, h11_le⟩

/-! ### Part 3: Full refresh leaf compiler -/

/-- Compact piece list for one immediate refresh record at `v`. -/
def refreshRecPieces {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (hid : RefreshHidRegs p) (rcv : RefreshRecvRegs p d₀) :
    Records (ports := ports) (pad := pad) v → List CompactPiece
  | .localMap => []
  | .bundle side =>
    let s := if side = 0 then outSide L_lvl ports hn nl slots v
      else refreshIncSide L_lvl ports hn nl slots v
    [.recv (rcv.recvOff (finSumFinEquiv s)) (rcv.restoredW (finSumFinEquiv s))]
  | .half side k =>
    let here := (output L_lvl ports hn nl slots).nodes.symm v
    [if side = 0 then
        .hid (hid.outOff k) (midReg ((input L_lvl).edges.symm ((here.1, k), here.2)))
      else
        let e := (base L_lvl).symm (here.1, k)
        .hid (hid.inOff k) (midReg ((input L_lvl).edges.symm (e, (arrival L_lvl e).symm here.2)))]
  | .restored side slot =>
    let s := if side = 0 then .inl (slots slot) else .inr (slots slot)
    [.recv (rcv.recvOff (finSumFinEquiv s)) (rcv.restoredW (finSumFinEquiv s))]
  | .tie (t, j, k) l =>
    let here := (output L_lvl ports hn nl slots).nodes.symm v
    let incBase := (base L_lvl).symm here
    [if l.val = 0 then
        if t = 0 then
          .hid (hid.outOff k) (midReg ((input L_lvl).edges.symm ((here.1, k), here.2)))
        else
          let e := (base L_lvl).symm (here.1, k)
          .hid (hid.inOff k) (midReg ((input L_lvl).edges.symm (e, (arrival L_lvl e).symm here.2)))
      else if t = 0 then
        .recv (rcv.outTieOff j) (midReg ((input L_lvl).edges.symm (here, j)))
      else
        .recv (rcv.incTieOff j) (midReg ((input L_lvl).edges.symm
          (incBase, (arrival L_lvl incBase).symm j)))]
  | .arc e =>
    let s := arcSide L_lvl ports hn nl slots v e
    [.recv (rcv.recvOff (finSumFinEquiv s)) (rcv.restoredW (finSumFinEquiv s))]

/-- Build the `CompactOp.refresh` from already-emitted hidden and received register bundles. -/
def buildRefreshOp {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (anchorIdx : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (O : RefreshOrders ports pad v)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : Fin (2 ^ p) → D → ℕ)
    (hid : RefreshHidRegs p) (rcv : RefreshRecvRegs p d₀) : CompactOp :=
  let outNum := output L_lvl ports hn nl slots
  let here := outNum.nodes.symm v
  let portIdx := (finProdFinEquiv.symm v.1).2
  let fieldSpecs := List.ofFn fun i : Fin O.count =>
    refreshRecPieces L_lvl ports hn nl slots v midReg hid rcv (O.order.symm i)
  let payloadRegs := (List.finRange (2 ^ p)).flatMap fun a =>
    List.ofFn fun d : Fin O.dirCount => refWordReg a (O.dirs.symm d)
  let mapSpec : CompactCopyMapSpec :=
    { portIdx := portIdx.val
      copiesReg := rcv.copiesR
      dirRegs := List.ofFn rcv.dirRegs
      anchor := anchorIdx
      supply := List.ofFn fun k => (O.order (arcKey ports v (O.inc k))).val
      payloadRegs := payloadRegs
      tieFields := List.ofFn fun q => (O.order (tieKey ports v (O.ties q))).val
      tieWidthRegs := List.ofFn fun q => midReg (planTieArc L_lvl here.1 (O.ties q).1) }
  let oldOut := [[.hid hid.zeroR hid.hiddenR]]
  .refresh ⟨hid.hiddenR, fieldSpecs, [mapSpec], oldOut⟩

/-- Compile a single refresh leaf at position `v` using pre-refresh arc width registers `midReg`
and refresh-word registers `refWordReg`. -/
def compileRefreshLeafAt {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power anchorIdx : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (O : RefreshOrders ports pad v)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    (refWordReg : Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) : CompactOp × List CompactReg :=
  let hid := emitRefreshHidRegs L_lvl ports hn nl slots v midReg prog
  let rcv := emitRefreshRecvRegs L_lvl ports hn nl slots res power v midReg refWordReg hid.prog
  (buildRefreshOp L_lvl ports hn nl slots anchorIdx v O midReg refWordReg hid rcv, rcv.prog)

/-- Exact number of register instructions appended by `compileRefreshLeafAt`. -/
def refreshLeafRegCount (p d₀ : ℕ) : ℕ :=
  refreshHidRegCount p + refreshRecvRegCount p d₀

theorem compileRefreshLeafAt_prefix {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power anchorIdx : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (O : RefreshOrders ports pad v)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) :
    prog <+: (compileRefreshLeafAt L_lvl ports hn nl slots res power anchorIdx v O
      midReg refWordReg prog).2 :=
  (emitRefreshHidRegs_prefix ..).trans (emitRefreshRecvRegs_prefix ..)

theorem compileRefreshLeafAt_length {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power anchorIdx : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (O : RefreshOrders ports pad v)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) :
    (compileRefreshLeafAt L_lvl ports hn nl slots res power anchorIdx v O
      midReg refWordReg prog).2.length = prog.length + refreshLeafRegCount p d₀ := by
  unfold compileRefreshLeafAt refreshLeafRegCount
  dsimp only
  rw [emitRefreshRecvRegs_length, emitRefreshHidRegs_length, Nat.add_assoc]

theorem buildRefreshOp_bounded {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (anchorIdx : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (O : RefreshOrders ports pad v)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ)
    (hid : RefreshHidRegs p) (rcv : RefreshRecvRegs p d₀) {M L : ℕ}
    (hmid : ∀ a, midReg a ≤ M) (href : ∀ k d, refWordReg k d ≤ M)
    (hhidR : hid.hiddenR ≤ M) (hzeroR : hid.zeroR ≤ M)
    (houtOff : ∀ k, hid.outOff k ≤ M) (hinOff : ∀ k, hid.inOff k ≤ M)
    (hcop : rcv.copiesR ≤ M) (hdir : ∀ i, rcv.dirRegs i ≤ M)
    (hrestW : ∀ s, rcv.restoredW s ≤ M) (hrecvO : ∀ s, rcv.recvOff s ≤ M)
    (houtT : ∀ j, rcv.outTieOff j ≤ M) (hincT : ∀ j, rcv.incTieOff j ≤ M)
    (hL : max (tieEnum p).length
      (max O.count (max O.incCount (max O.tieCount (max (2 ^ p * O.dirCount) 2)))) ≤ L)
    (hM : max (2 ^ p) (max O.count anchorIdx) ≤ M) :
    (buildRefreshOp L_lvl ports hn nl slots anchorIdx v O midReg refWordReg
      hid rcv).Bounded M L := by
  unfold buildRefreshOp
  dsimp only [CompactOp.Bounded, CompactCopyStageSpec.Bounded, CompactCopyMapSpec.Bounded,
    CompactPiece.Bounded]
  simp only [max_le_iff] at hL hM
  obtain ⟨hL_tEnum, hL_cnt, hL_inc, hL_tie, hL_dir, hL_two⟩ := hL
  obtain ⟨hM_2p, hM_cnt, hM_anc⟩ := hM
  have h1 : 1 ≤ L := Nat.le_of_succ_le hL_two
  have hidx (i : Fin O.count) : i.val ≤ M := i.isLt.le.trans hM_cnt
  simp only [List.forall_mem_singleton, List.length_singleton, List.flatMap_ofFn_prod,
    List.length_ofFn, List.forall_mem_ofFn_iff]
  refine ⟨hhidR, hL_cnt, ?_, h1, ?_, h1, h1, hzeroR, hhidR⟩
  · intro i
    rcases O.order.symm i with ⟨⟩ | side | ⟨side, k⟩ | ⟨side, slot⟩ | ⟨⟨t, j, k⟩, l⟩ | e
    · simp [refreshRecPieces]
    · simp [refreshRecPieces, h1, hrecvO, hrestW]
    · by_cases hs : side = 0 <;>
        simp [refreshRecPieces, hs, h1, houtOff, hinOff, hmid]
    · simp [refreshRecPieces, h1, hrecvO, hrestW]
    · by_cases hl : l.val = 0 <;> by_cases ht : t = 0 <;>
        simp [refreshRecPieces, hl, ht, h1,
          houtOff, hinOff, houtT, hincT, hmid]
    · simp [refreshRecPieces, h1, hrecvO, hrestW]
  · exact ⟨(Fin.isLt _).le.trans hM_2p, hcop, hL_tEnum, hdir, hM_anc, hL_inc, fun _ => hidx _,
      hL_dir, fun _ => href _ _, hL_tie, fun _ => hidx _, hL_tie, fun _ => hmid _⟩

theorem compileRefreshLeafAt_bounded {D : Type} [Fintype D] {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
    (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (res power anchorIdx : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (O : RefreshOrders ports pad v)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) {M L B_bits : ℕ}
    (hp : ∀ g ∈ prog, g.Bounded M L B_bits)
    (hmid : ∀ a, midReg a ≤ M) (href : ∀ k d, refWordReg k d ≤ M)
    (hL : max (2 ^ p + 2 ^ p)
      (max (d₀ + d₀) (max (tieEnum p).length
        (max O.count (max O.incCount (max O.tieCount (max (2 ^ p * O.dirCount) 2)))))) ≤ L)
    (hM : max (prog.length + refreshLeafRegCount p d₀)
      (max (res * power) (max power (max (2 ^ p) (max O.count anchorIdx)))) ≤ M) :
    (∀ g ∈ (compileRefreshLeafAt L_lvl ports hn nl slots res power anchorIdx v O
        midReg refWordReg prog).2, g.Bounded M L B_bits) ∧
      (compileRefreshLeafAt L_lvl ports hn nl slots res power anchorIdx v O
        midReg refWordReg prog).1.Bounded M L := by
  obtain ⟨halves, hL⟩ := max_le_iff.mp hL
  obtain ⟨wires, hLop⟩ := max_le_iff.mp hL
  obtain ⟨total, hM⟩ := max_le_iff.mp hM
  obtain ⟨copies, hM⟩ := max_le_iff.mp hM
  obtain ⟨exponent, hMop⟩ := max_le_iff.mp hM
  rw [refreshLeafRegCount, ← Nat.add_assoc] at total
  have entries : 2 ^ p + 1 ≤ L := (Nat.add_le_add_left Nat.one_le_two_pow _).trans halves
  unfold compileRefreshLeafAt
  extract_lets hid rcv
  obtain ⟨hidRegs, hidden, zero, outOff, inOff⟩ :=
    emitRefreshHidRegs_bounded L_lvl ports hn nl slots v midReg prog hp hmid
      (max_le entries ((Nat.add_le_add_right Nat.one_le_two_pow 1).trans entries))
      (Nat.le_of_add_right_le total)
  have hhidLen : hid.prog.length = prog.length + refreshHidRegCount p :=
    emitRefreshHidRegs_length ..
  obtain ⟨recvRegs, count, dirs, restored, offsets, outTie, inTie⟩ :=
    emitRefreshRecvRegs_bounded L_lvl ports hn nl slots res power v midReg refWordReg
      hid.prog hidRegs hmid href (max_le entries (max_le wires (le_of_max_le_left hLop)))
      (max_le (by rw [hhidLen]; exact total) (max_le copies exponent))
  exact ⟨recvRegs, buildRefreshOp_bounded L_lvl ports hn nl slots anchorIdx v O midReg refWordReg
    hid rcv hmid href hidden zero outOff inOff count dirs restored offsets outTie inTie hLop hMop⟩

/-! ### Part 4: Exact soundness of `compileRefreshLeafAt` -/

/-- Soundness of the hidden-wire register bundle. -/
theorem emitRefreshHidRegs_sound {K D : Type} [Field K] [Fintype D]
    {n p r d₀ pad : ℕ}
    (L_lvl : Level n (2 ^ p) (p + r)) (N : L_lvl.Network K)
    (ports : RotationMap (Fin (2 ^ p)) D) (hn : 2 ≤ 2 ^ p)
    (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)
    (v : Fin (n * 2 ^ p) × BitString r) (midReg : Arc n (2 ^ p) (p + r) → ℕ)
    {bound Wmax : ℕ} {halo : List Bool} {prog prog' : List CompactReg}
    (hpref : (emitRefreshHidRegs L_lvl ports hn nl slots v midReg prog).prog <+: prog')
    (hmid : ∀ a,
      let here := (output L_lvl ports hn nl slots).nodes.symm v
      let (edge, _) := (input L_lvl).edges a
      edge.1 = here.1 ∨ (base L_lvl edge).1 = here.1 →
      midReg a < prog.length ∧
      (runCompactRegs bound halo prog).getD (midReg a) 0 = N.width a ∧ N.width a ≤ Wmax)
    (hbd : 2 * (2 ^ p * Wmax) ≤ bound) :
    let h := emitRefreshHidRegs L_lvl ports hn nl slots v midReg prog
    let regs' := runCompactRegs bound halo prog'
    regVal bound regs' h.hiddenR = hiddenWidth L_lvl N ports hn nl slots v ∧
    regVal bound regs' h.zeroR = 0 ∧
    (∀ k, regVal bound regs' (h.outOff k) =
      Packing.offset (outHalfWidth L_lvl N ports hn nl slots v) id k) ∧
    (∀ k, regVal bound regs' (h.inOff k) =
      (∑ k', outHalfWidth L_lvl N ports hn nl slots v k') +
        Packing.offset (inHalfWidth L_lvl N ports hn nl slots v) id k) := by
  let outNum := output L_lvl ports hn nl slots
  let here := outNum.nodes.symm v
  let regs' := runCompactRegs bound halo prog'
  have hmid_out : ∀ k j : Fin (2 ^ p),
      let a := (input L_lvl).edges.symm ((here.1, k), j)
      midReg a < prog.length ∧
      (runCompactRegs bound halo prog).getD (midReg a) 0 = (plan L_lvl N).width (here.1, k) j ∧
      (plan L_lvl N).width (here.1, k) j ≤ Wmax := fun k j => by
    have h := hmid ((input L_lvl).edges.symm ((here.1, k), j))
    rw [Equiv.apply_symm_apply] at h
    exact h (.inl rfl)
  have hmid_in : ∀ k j : Fin (2 ^ p),
      let e := (base L_lvl).symm (here.1, k)
      let a := (input L_lvl).edges.symm (e, j)
      midReg a < prog.length ∧
      (runCompactRegs bound halo prog).getD (midReg a) 0 = (plan L_lvl N).width e j ∧
      (plan L_lvl N).width e j ≤ Wmax := fun k j => by
    have h := hmid ((input L_lvl).edges.symm ((base L_lvl).symm (here.1, k), j))
    rw [Equiv.apply_symm_apply] at h
    exact h (.inr (by rw [Equiv.apply_symm_apply]))
  have houtSum_le : (∑ k, outHalfWidth L_lvl N ports hn nl slots v k) ≤ 2 ^ p * Wmax := by
    calc _ ≤ ∑ _ : Fin (2 ^ p), Wmax := Finset.sum_le_sum fun k _ => (hmid_out k here.2).2.2
      _ = 2 ^ p * Wmax := by simp
  have hinSum_le : (∑ k, inHalfWidth L_lvl N ports hn nl slots v k) ≤ 2 ^ p * Wmax := by
    calc _ ≤ ∑ _ : Fin (2 ^ p), Wmax := Finset.sum_le_sum fun k _ => (hmid_in k _).2.2
      _ = 2 ^ p * Wmax := by simp
  have hhid_le : hiddenWidth L_lvl N ports hn nl slots v ≤ bound := by
    unfold hiddenWidth; omega
  unfold emitRefreshHidRegs at hpref ⊢
  extract_lets outHalfW inHalfW r1 r2 r3 r0 r4 r5 at hpref
  have hp01 : prog <+: r1.2 := emitReg_prefix ..
  have hp12 : r1.2 <+: r2.2 := emitReg_prefix ..
  have hp23 : r2.2 <+: r3.2 := emitReg_prefix ..
  have hp30 : r3.2 <+: r0.2 := emitReg_prefix ..
  have hp04' : r0.2 <+: r4.2 := emitFinRegs_prefix ..
  have hp45 : r4.2 <+: r5.2 := emitFinRegs_prefix ..
  have h4' : r4.2 <+: prog' := hp45.trans hpref
  have h0' : r0.2 <+: prog' := hp04'.trans h4'
  have h3' : r3.2 <+: prog' := hp30.trans h0'
  have hr1_val : (runCompactRegs bound halo r1.2).getD r1.1 0 =
      ∑ k, outHalfWidth L_lvl N ports hn nl slots v k := by
    have hraw : (CompactReg.sum (List.ofFn outHalfW)).evalRaw halo
        (runCompactRegs bound halo prog) = ∑ k, outHalfWidth L_lvl N ports hn nl slots v k := by
      simp only [CompactReg.evalRaw, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
      refine Finset.sum_congr rfl fun k _ => (hmid_out k here.2).2.1
    exact getD_runCompactRegs_append_last hraw (houtSum_le.trans (by omega))
  have hr2_val : (runCompactRegs bound halo r2.2).getD r2.1 0 =
      ∑ k, inHalfWidth L_lvl N ports hn nl slots v k := by
    have hraw : (CompactReg.sum (List.ofFn inHalfW)).evalRaw halo
        (runCompactRegs bound halo r1.2) = ∑ k, inHalfWidth L_lvl N ports hn nl slots v k := by
      simp only [CompactReg.evalRaw, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h := hmid_in k ((arrival L_lvl ((base L_lvl).symm (here.1, k))).symm here.2)
      rw [getD_runCompactRegs_of_prefix hp01 h.1, h.2.1]; rfl
    exact getD_runCompactRegs_append_last hraw (hinSum_le.trans (by omega))
  have hr3_val : (runCompactRegs bound halo r3.2).getD r3.1 0 =
      hiddenWidth L_lvl N ports hn nl slots v := by
    have hraw : (CompactReg.sum [r1.1, r2.1]).evalRaw halo (runCompactRegs bound halo r2.2) =
        hiddenWidth L_lvl N ports hn nl slots v := by
      simp only [CompactReg.evalRaw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero]
      rw [getD_runCompactRegs_of_prefix hp12 (emitReg_lt ..), hr1_val, hr2_val]
      rfl
    exact getD_runCompactRegs_append_last hraw hhid_le
  have hr0_val : (runCompactRegs bound halo r0.2).getD r0.1 0 = 0 :=
    getD_runCompactRegs_append_last (by rfl) (Nat.zero_le _)
  have hp00 : prog <+: r0.2 := ((hp01.trans hp12).trans hp23).trans hp30
  have hr4_val := getD_runCompactRegs_offsets (prog := r0.2) (input := halo) outHalfW
    (outHalfWidth L_lvl N ports hn nl slots v)
    (fun k => by
      have h := hmid_out k here.2
      exact ⟨h.1.trans_le hp00.length_le, (getD_runCompactRegs_of_prefix hp00 h.1).trans h.2.1⟩)
    (houtSum_le.trans (by omega : 2 ^ p * Wmax ≤ bound))
  have hp04 : prog <+: r4.2 := hp00.trans hp04'
  have hr5_val : ∀ k : Fin (2 ^ p), (runCompactRegs bound halo r5.2).getD (r5.1 k) 0 =
      (∑ k', outHalfWidth L_lvl N ports hn nl slots v k') +
        Packing.offset (inHalfWidth L_lvl N ports hn nl slots v) id k :=
    getD_runCompactRegs_emitFinRegs _ _
      (fun k rs hrs => by
        simp only [CompactReg.evalRaw, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn,
          Function.comp_apply]
        have hp14 : r1.2 <+: r4.2 := ((hp12.trans hp23).trans hp30).trans hp04'
        rw [hrs _ ((emitReg_lt ..).trans_le hp14.length_le),
          getD_runCompactRegs_of_prefix hp14 (emitReg_lt ..), hr1_val]
        congr 1
        rw [Packing.offset_id_eq_sum]
        refine Finset.sum_congr rfl fun k' _ => ?_
        have h := hmid_in (Fin.castLE k.isLt.le k')
          ((arrival L_lvl ((base L_lvl).symm (here.1, Fin.castLE k.isLt.le k'))).symm here.2)
        rw [hrs _ (h.1.trans_le hp04.length_le), getD_runCompactRegs_of_prefix hp04 h.1, h.2.1]
        rfl)
      (fun k => by
        have hle := (Nat.le_add_right _ _).trans (Packing.offset_add_le_sum
          (inHalfWidth L_lvl N ports hn nl slots v) id k)
        have : (∑ k', outHalfWidth L_lvl N ports hn nl slots v k') +
            Packing.offset (inHalfWidth L_lvl N ports hn nl slots v) id k ≤
            hiddenWidth L_lvl N ports hn nl slots v := by unfold hiddenWidth; omega
        exact this.trans hhid_le)
  change regVal bound regs' r3.1 = _ ∧ regVal bound regs' r0.1 = _ ∧
    (∀ k, regVal bound regs' (r4.1 k) = _) ∧ (∀ k, regVal bound regs' (r5.1 k) = _)
  exact ⟨regVal_runCompactRegs_of_prefix h3' (emitReg_lt ..) hr3_val,
    regVal_runCompactRegs_of_prefix h0' (emitReg_lt ..) hr0_val,
    fun k => regVal_runCompactRegs_of_prefix h4' (emitFinRegs_lt ..) (hr4_val k),
    fun k => regVal_runCompactRegs_of_prefix hpref (emitFinRegs_lt ..) (hr5_val k)⟩

/-- Soundness of the received-wire and template register bundle. -/
theorem emitRefreshRecvRegs_sound {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (v_valid : T.Valid) {n r : ℕ}
    (L_lvl : Level n (2 ^ T.port) (T.port + r)) (N : L_lvl.Network K)
    (term : (plan L_lvl N).PortTerm (G := T.graph) (K := K))
    (indexed : term.IndexedPayload T.degree T.resolution T.power T.portRate T.portCharge)
    {dir : Fin n × BitString r → RefreshTie (Fin (2 ^ T.port)) → Fin (T.resolution + 1)}
    (hdir : ∀ y a, (dir y a).val =
      (plan L_lvl N).blockWidth y a / ((term.template y).copies * T.power) + 1)
    (v : Fin (n * 2 ^ T.port) × BitString r)
    (midReg : Arc n (2 ^ T.port) (T.port + r) → ℕ)
    (refWordReg : Fin (2 ^ T.port) → D → ℕ)
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog prog' : List CompactReg}
    (hpref : (emitRefreshRecvRegs L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots
      T.resolution T.power v midReg refWordReg prog).prog <+: prog')
    (hmid : ∀ a,
      let here := (output L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots).nodes.symm v
      let (edge, _) := (input L_lvl).edges a
      edge.1 = here.1 ∨ (base L_lvl edge).1 = here.1 →
      midReg a < prog.length ∧
      (runCompactRegs bound halo prog).getD (midReg a) 0 = N.width a ∧ N.width a ≤ Wmax)
    (href : ∀ pIdx d,
      let here := (output L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots).nodes.symm v
      refWordReg pIdx d < prog.length ∧
      (runCompactRegs bound halo prog).getD (refWordReg pIdx d) 0 =
        ((indexed.indices here.1).val (pIdx, d)).val ∧
      ((indexed.indices here.1).val (pIdx, d)).val ≤ WordMax)
    (hbd : (2 * T.degree + 2 * 2 ^ T.port + 2) *
        ((2 ^ T.port + 1) * Wmax + (Wmax + 1) * (T.power + 1) + WordMax + T.resolution + 1) ≤
      bound) :
    let outNum := output L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots
    let next := L_lvl.refresh T.graph v_valid.portOrder v_valid.loopless T.slots
    let here := outNum.nodes.symm v
    let rcv := emitRefreshRecvRegs L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots
      T.resolution T.power v midReg refWordReg prog
    let regs' := runCompactRegs bound halo prog'
    regVal bound regs' rcv.copiesR = (term.template here.1).copies ∧
    (∀ idx : Fin (tieEnum T.port).length,
      regs'.getD (rcv.dirRegs idx) 0 = (dir here.1 ((tieEnum T.port)[idx])).val) ∧
    (∀ s : Fin (T.degree + T.degree),
      regVal bound regs' (rcv.restoredW s) =
        levelRecWidth next v (restoredWidth L_lvl N T.graph v_valid.portOrder v_valid.loopless
          T.slots term) s) ∧
    (∀ s : Fin (T.degree + T.degree),
      regVal bound regs' (rcv.recvOff s) =
        Packing.offset (levelRecWidth next v (restoredWidth L_lvl N T.graph
          v_valid.portOrder v_valid.loopless T.slots term)) id s) ∧
    (∀ j : Fin (2 ^ T.port),
      regVal bound regs' (rcv.outTieOff j) =
        recvOffset L_lvl N T.graph v_valid.portOrder v_valid.loopless T.slots v term
            (outSide L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots v) +
          Packing.offset ((plan L_lvl N).width here) id j) ∧
    (∀ j : Fin (2 ^ T.port),
      regVal bound regs' (rcv.incTieOff j) =
        recvOffset L_lvl N T.graph v_valid.portOrder v_valid.loopless T.slots v term
            (incSide L_lvl N T.graph v_valid.portOrder v_valid.loopless T.slots v) +
          Packing.offset ((plan L_lvl N).width ((plan L_lvl N).base.symm here)) id
            (((plan L_lvl N).arrival ((plan L_lvl N).base.symm here)).symm j)) := by
  let outNum := output L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots
  let next := L_lvl.refresh T.graph v_valid.portOrder v_valid.loopless T.slots
  let here := outNum.nodes.symm v
  let regs' := runCompactRegs bound halo prog'
  set U := (2 ^ T.port + 1) * Wmax + (Wmax + 1) * (T.power + 1) + WordMax + T.resolution + 1
  have hunit : 2 ^ T.port * Wmax + (Wmax + 1) * T.power + WordMax ≤ U := by
    have h1 : 2 ^ T.port * Wmax ≤ (2 ^ T.port + 1) * Wmax :=
      Nat.mul_le_mul_right Wmax (Nat.le_succ _)
    have h2 : (Wmax + 1) * T.power ≤ (Wmax + 1) * (T.power + 1) :=
      Nat.mul_le_mul_left (Wmax + 1) (Nat.le_succ _)
    omega
  have hU_le : U ≤ bound := (Nat.le_mul_of_pos_left U (by omega)).trans hbd
  have hW_U : Wmax + 1 ≤ U := by
    have h1 : Wmax + 1 ≤ (Wmax + 1) * (T.power + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hmid_tie (a : RefreshTie (Fin (2 ^ T.port))) :=
    hmid (planTieArc L_lvl here.1 a) (planTieArc_incident L_lvl here.1 a)
  have hcop := regionCopies_le L_lvl N T.resolution T.power here.1 (fun a => (hmid_tie a).2.2)
  -- Both orientations of an external bundle read the same incident region.
  have hbundle (vp : (Fin n × BitString r) × Fin (2 ^ T.port))
      (hv : vp = here ∨ base L_lvl vp = here) (k : Fin (2 ^ T.port)) := by
    have h := hmid ((input L_lvl).edges.symm (vp, k))
    rw [Equiv.apply_symm_apply] at h
    exact h (hv.imp (congrArg Prod.fst) (congrArg Prod.fst))
  have hbundleSum (vp : (Fin n × BitString r) × Fin (2 ^ T.port))
      (hv : vp = here ∨ base L_lvl vp = here) : ∑ k, (plan L_lvl N).width vp k ≤ U := by
    calc
      _ ≤ ∑ _ : Fin (2 ^ T.port), Wmax := Finset.sum_le_sum fun k _ => (hbundle vp hv k).2.2
      _ = 2 ^ T.port * Wmax := by simp
      _ ≤ U := by omega
  unfold emitRefreshRecvRegs at hpref ⊢
  extract_lets r6 r7 r8 r9 r10 r11 at hpref
  have hp56 : prog <+: r6.2 := emitReg_prefix ..
  have hp67 : r6.2 <+: r7.2 := emitFinRegs_prefix ..
  have hp78 : r7.2 <+: r8.2 := emitFinRegs_prefix ..
  have hp89 : r8.2 <+: r9.2 := emitFinRegs_prefix ..
  have hp910 : r9.2 <+: r10.2 := emitFinRegs_prefix ..
  have hp1011 : r10.2 <+: r11.2 := emitFinRegs_prefix ..
  have h10' : r10.2 <+: prog' := hp1011.trans hpref
  have h9' : r9.2 <+: prog' := hp910.trans h10'
  have h8' : r8.2 <+: prog' := hp89.trans h9'
  have h7' : r7.2 <+: prog' := hp78.trans h8'
  have h6' : r6.2 <+: prog' := hp67.trans h7'
  have hr6_val : (runCompactRegs bound halo r6.2).getD r6.1 0 = (term.template here.1).copies := by
    have h6 := emitRegionCopies_sound L_lvl N T.resolution T.power here.1 midReg hmid_tie
      (hW_U.trans hU_le)
    rw [← indexed.copies_eq here.1]
    exact h6
  have hr7_val : ∀ idx : Fin (tieEnum T.port).length,
      (runCompactRegs bound halo r7.2).getD (r7.1 idx) 0 =
        (dir here.1 ((tieEnum T.port)[idx])).val :=
    getD_runCompactRegs_emitFinRegs _ _
      (fun idx rs hrs => by
        simp only [CompactReg.evalRaw]
        have ht := hmid_tie ((tieEnum T.port)[idx])
        have hr6_lt : r6.1 < r6.2.length := emitReg_lt ..
        rw [hrs _ (ht.1.trans_le hp56.length_le), getD_runCompactRegs_of_prefix hp56 ht.1, ht.2.1,
          ← blockWidth_eq_planTieArc, hrs _ hr6_lt, hr6_val,
          hdir here.1 ((tieEnum T.port)[idx])])
      (fun idx => (Nat.le_of_lt_succ (dir here.1 ((tieEnum T.port)[idx])).isLt).trans
        ((by omega : T.resolution ≤ U).trans hU_le))
  have hp07 : prog <+: r7.2 := hp56.trans hp67
  let widths := levelRecWidth next v (restoredWidth L_lvl N T.graph v_valid.portOrder
    v_valid.loopless T.slots term)
  -- A restored wire is a whole bundle, a grid header plus payload, or padding.
  have hrest (s : Fin (T.degree + T.degree)) :
      widths s ≤ U ∧ ∀ rs : List ℕ,
        (∀ k < r7.2.length, rs.getD k 0 = (runCompactRegs bound halo r7.2).getD k 0) →
        (refreshRestoredReg L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots T.power
          r6.1 v midReg refWordReg s).evalRaw halo rs = widths s := by
    unfold widths levelRecWidth restoredWidth refreshRestoredReg
    dsimp only
    have hinc := halfArc_incident_region L_lvl T.graph v_valid.portOrder v_valid.loopless
      T.slots v (finSumFinEquiv.symm s)
    cases ha : (output L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots).edges.symm
        ((L_lvl.refresh T.graph v_valid.portOrder v_valid.loopless T.slots).halfArc v
          (finSumFinEquiv.symm s)) with
    | mk vp sl =>
      dsimp only at hinc
      rw [ha] at hinc
      rcases sl with ⟨⟩ | dir' | pad'
      · refine ⟨hbundleSum vp hinc, fun rs hrs => ?_⟩
        simp only [CompactReg.evalRaw, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
        change ∑ k : Fin (2 ^ T.port), rs.getD (midReg ((input L_lvl).edges.symm (vp, k))) 0 =
          ∑ k : Fin (2 ^ T.port), (plan L_lvl N).width vp k
        refine Finset.sum_congr rfl fun k _ => ?_
        have h := hbundle vp hinc k
        rw [hrs _ (h.1.trans_le hp07.length_le), getD_runCompactRegs_of_prefix hp07 h.1]
        exact h.2.1
      · have hvp : vp.1 = here.1 := by
          rcases hinc with h | h
          · exact congrArg Prod.fst h
          · simpa [PortRefresh.route] using congrArg Prod.fst h
        have href' := href vp.2 dir'
        change term.width vp.1 (vp.2, dir') ≤ U ∧
          ∀ rs : List ℕ, _ → _ = term.width vp.1 (vp.2, dir')
        rw [hvp, term.width_eq_indexed indexed here.1 (vp.2, dir')]
        refine ⟨(Nat.add_le_add (Nat.mul_le_mul_right T.power hcop) href'.2.2).trans
          (by omega), fun rs hrs => ?_⟩
        have hr6_lt : r6.1 < r6.2.length := emitReg_lt ..
        simp only [CompactReg.evalRaw]
        rw [hrs _ (hr6_lt.trans_le hp67.length_le),
          getD_runCompactRegs_of_prefix hp67 hr6_lt, hr6_val,
          hrs _ (href'.1.trans_le hp07.length_le),
          getD_runCompactRegs_of_prefix hp07 href'.1, href'.2.1, ← indexed.copies_eq here.1]
      · exact ⟨Nat.zero_le _, fun _ _ => rfl⟩
  have hr8_val : ∀ s, (runCompactRegs bound halo r8.2).getD (r8.1 s) 0 = widths s :=
    getD_runCompactRegs_emitFinRegs _ widths (fun s => (hrest s).2)
      (fun s => (hrest s).1.trans hU_le)
  have hrecvSum_le : ∑ s, widths s ≤ (T.degree + T.degree) * U := by
    calc
      _ ≤ ∑ _ : Fin (T.degree + T.degree), U := Finset.sum_le_sum fun s _ => (hrest s).1
      _ = _ := by simp
  have hrecvSum_bd : ∑ s, widths s ≤ bound :=
    hrecvSum_le.trans ((Nat.mul_le_mul_right U (by omega)).trans hbd)
  have htie_le (side : Fin T.degree ⊕ Fin T.degree) (row : Fin (2 ^ T.port) → ℕ)
      (hrow : ∑ k, row k ≤ U) (j : Fin (2 ^ T.port)) :
      Packing.offset widths id (finSumFinEquiv side) + Packing.offset row id j ≤ bound := by
    calc
      _ ≤ (T.degree + T.degree) * U + U := Nat.add_le_add
        (((Nat.le_add_right ..).trans (Packing.offset_add_le_sum _ id _)).trans hrecvSum_le)
        (((Nat.le_add_right ..).trans (Packing.offset_add_le_sum _ id _)).trans hrow)
      _ = (T.degree + T.degree + 1) * U := (Nat.succ_mul ..).symm
      _ ≤ _ := (Nat.mul_le_mul_right U (by omega)).trans hbd
  have hr9_val : ∀ s, (runCompactRegs bound halo r9.2).getD (r9.1 s) 0 =
      Packing.offset widths id s :=
    getD_runCompactRegs_offsets r8.1 widths (fun s => ⟨emitFinRegs_lt .., hr8_val s⟩) hrecvSum_bd
  have hp09 : prog <+: r9.2 := (hp07.trans hp78).trans hp89
  -- Incoming and outgoing ties differ only in the side, the bundle, and its port ordering.
  have hties {q : List CompactReg} (hq : r9.2 <+: q) (side : Fin T.degree ⊕ Fin T.degree)
      (vp : (Fin n × BitString r) × Fin (2 ^ T.port)) (hv : vp = here ∨ base L_lvl vp = here)
      (order : Fin (2 ^ T.port) → Fin (2 ^ T.port)) :
      let result := emitFinRegs (fun j =>
        CompactReg.sum (r9.1 (finSumFinEquiv side) ::
          List.ofFn fun k : Fin (order j).val =>
            midReg ((input L_lvl).edges.symm (vp, Fin.castLE (order j).isLt.le k)))) q
      ∀ j, (runCompactRegs bound halo result.2).getD (result.1 j) 0 =
        Packing.offset widths id (finSumFinEquiv side) +
          Packing.offset ((plan L_lvl N).width vp) id (order j) := by
    refine getD_runCompactRegs_emitFinRegs _ _ ?_
      (fun j => htie_le side _ (hbundleSum vp hv) (order j))
    intro j rs hrs
    simp only [CompactReg.evalRaw, List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn,
      Function.comp_apply]
    have h9 : r9.1 (finSumFinEquiv side) < r9.2.length := emitFinRegs_lt ..
    rw [hrs _ (h9.trans_le hq.length_le), getD_runCompactRegs_of_prefix hq h9, hr9_val]
    refine congrArg₂ (· + ·) rfl ?_
    rw [Packing.offset_id_eq_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h := hbundle vp hv (Fin.castLE (order j).isLt.le k)
    have hp := hp09.trans hq
    rw [hrs _ (h.1.trans_le hp.length_le), getD_runCompactRegs_of_prefix hp h.1]
    exact h.2.1
  have hr10_val := hties (List.prefix_refl r9.2)
    (outSide L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots v) here (.inl rfl) id
  have hr11_val := hties hp910
    (refreshIncSide L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots v)
    ((base L_lvl).symm here) (.inr (Equiv.apply_symm_apply ..))
    (arrival L_lvl ((base L_lvl).symm here)).symm
  change regVal bound regs' r6.1 = _ ∧ (∀ idx, regs'.getD (r7.1 idx) 0 = _) ∧
    (∀ s, regVal bound regs' (r8.1 s) = _) ∧ (∀ s, regVal bound regs' (r9.1 s) = _) ∧
    (∀ j, regVal bound regs' (r10.1 j) = _) ∧ (∀ j, regVal bound regs' (r11.1 j) = _)
  exact ⟨regVal_runCompactRegs_of_prefix h6' (emitReg_lt ..) hr6_val,
    fun i => (getD_runCompactRegs_of_prefix h7' (emitFinRegs_lt ..)).trans (hr7_val i),
    fun s => regVal_runCompactRegs_of_prefix h8' (emitFinRegs_lt ..) (hr8_val s),
    fun s => regVal_runCompactRegs_of_prefix h9' (emitFinRegs_lt ..) (hr9_val s),
    fun j => regVal_runCompactRegs_of_prefix h10' (emitFinRegs_lt ..) (hr10_val j),
    fun j => regVal_runCompactRegs_of_prefix hpref (emitFinRegs_lt ..) (hr11_val j)⟩

/-- **Exact soundness of `compileRefreshLeafAt`**: on any register extension `prog'` whose
pre-refresh arc widths and refresh words match `(N, term, indexed, fg)` on region `here.1`,
materializing the emitted `CompactOp.refresh` under `numberedCatalog label T`
yields the exact recipe of `RefreshNumbering.refreshData` under `laneOrders canonicalOrders`. -/
theorem compileRefreshLeafAt_sound {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    {num : ℕ} {scalar : Fin num → K}
    (label : K → ℕ) (hlabel : ∀ i, label (scalar i) = i.val)
    (T : BlockTables K D) (v_valid : T.Valid) {n r : ℕ}
    (L_lvl : Level n (2 ^ T.port) (T.port + r)) (N : L_lvl.Network K)
    (term : (plan L_lvl N).PortTerm (G := T.graph) (K := K))
    (indexed : term.IndexedPayload T.degree T.resolution T.power T.portRate T.portCharge)
    {dir : Fin n × BitString r → RefreshTie (Fin (2 ^ T.port)) → Fin (T.resolution + 1)}
    (hdir : ∀ y a, (dir y a).val =
      (plan L_lvl N).blockWidth y a / ((term.template y).copies * T.power) + 1)
    (fg : term.FollowsGrid T.slot₀ T.table dir)
    (v : Fin (n * 2 ^ T.port) × BitString r)
    (bank : (RefreshNumbering.preparedTerm (hn := v_valid.portOrder) (nl := v_valid.loopless)
      (slots := T.slots) term).ScalarBank v scalar)
    (midReg : Arc n (2 ^ T.port) (T.port + r) → ℕ)
    (refWordReg : Fin (2 ^ T.port) → D → ℕ)
    {bound Wmax WordMax : ℕ} {halo : List Bool} {prog prog' : List CompactReg}
    (hpref : (compileRefreshLeafAt L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots
      T.resolution T.power
      (((laneOrders canonicalOrders).refresh T.graph (T.degree - (1 + Fintype.card D)) v).inc.symm
        ⟨((finProdFinEquiv.symm v.1).2, T.slot₀), Or.inl rfl⟩).val
      v ((laneOrders canonicalOrders).refresh T.graph (T.degree - (1 + Fintype.card D)) v)
      midReg refWordReg prog).2 <+: prog')
    (hmid : ∀ a,
      let here := (output L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots).nodes.symm v
      let (edge, _) := (input L_lvl).edges a
      edge.1 = here.1 ∨ (base L_lvl edge).1 = here.1 →
      midReg a < prog.length ∧
      (runCompactRegs bound halo prog).getD (midReg a) 0 = N.width a ∧ N.width a ≤ Wmax)
    (href : ∀ pIdx d,
      let here := (output L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots).nodes.symm v
      refWordReg pIdx d < prog.length ∧
      (runCompactRegs bound halo prog).getD (refWordReg pIdx d) 0 =
        ((indexed.indices here.1).val (pIdx, d)).val ∧
      ((indexed.indices here.1).val (pIdx, d)).val ≤ WordMax)
    (hbd : (2 * T.degree + 2 * 2 ^ T.port + 2) *
        ((2 ^ T.port + 1) * Wmax + (Wmax + 1) * (T.power + 1) + WordMax + T.resolution + 1) ≤
      bound) :
    let O := (laneOrders canonicalOrders).refresh T.graph (T.degree - (1 + Fintype.card D)) v
    let anc := (O.inc.symm ⟨((finProdFinEquiv.symm v.1).2, T.slot₀), Or.inl rfl⟩).val
    ((compileRefreshLeafAt L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots
        T.resolution T.power anc v O midReg refWordReg prog).1.materialize
        (numberedCatalog label T) bound (runCompactRegs bound halo prog')).Yields
      (runCompactRegs bound halo prog')
      (RefreshNumbering.refreshData L_lvl N T.graph v_valid.portOrder v_valid.loopless T.slots v
        term O bank).recipe := by
  let O := (laneOrders canonicalOrders).refresh T.graph (T.degree - (1 + Fintype.card D)) v
  let outNum := output L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots
  let here := outNum.nodes.symm v
  let regs' := runCompactRegs bound halo prog'
  set U := (2 ^ T.port + 1) * Wmax + (Wmax + 1) * (T.power + 1) + WordMax + T.resolution + 1
  have hhid_bd : 2 * (2 ^ T.port * Wmax) ≤ bound := by
    refine (Nat.mul_le_mul (Nat.le_add_left 2 (2 * T.degree + 2 * 2 ^ T.port)) ?_).trans hbd
    exact (Nat.mul_le_mul_right Wmax (Nat.le_add_right _ 1)).trans (by omega)
  unfold compileRefreshLeafAt buildRefreshOp at hpref ⊢
  extract_lets hid rcv at hpref
  dsimp only
  have hhid_pref : hid.prog <+: prog' := (emitRefreshRecvRegs_prefix ..).trans hpref
  have h0_hid : prog <+: hid.prog := emitRefreshHidRegs_prefix ..
  have h0_pref : prog <+: prog' := h0_hid.trans hhid_pref
  obtain ⟨hhid_eq, hzero_eq, houtOff_eq, hinOff_eq⟩ :=
    emitRefreshHidRegs_sound L_lvl N T.graph v_valid.portOrder v_valid.loopless
      T.slots v midReg hhid_pref hmid hhid_bd
  obtain ⟨hcop_eq, hdir_eq, hrestW_eq, hrecvO_eq, houtT_eq, hincT_eq⟩ :=
    emitRefreshRecvRegs_sound T v_valid L_lvl N term indexed hdir v midReg refWordReg
      hpref (fun a ha => bounded_register_of_prefix h0_hid (hmid a ha))
      (fun p d => bounded_register_of_prefix h0_hid (href p d)) hbd
  have hmid_val : ∀ a,
      ((input L_lvl).edges a).1.1 = here.1 ∨ (base L_lvl ((input L_lvl).edges a).1).1 = here.1 →
      regVal bound regs' (midReg a) = N.width a := fun a ha => by
    have h := hmid a ha
    exact regVal_runCompactRegs_of_prefix h0_pref h.1 h.2.1
  have hmid_out : ∀ k j : Fin (2 ^ T.port),
      regVal bound regs' (midReg ((input L_lvl).edges.symm ((here.1, k), j))) =
        (plan L_lvl N).width (here.1, k) j := fun k j =>
    hmid_val ((input L_lvl).edges.symm ((here.1, k), j))
      (Or.inl (by rw [Equiv.apply_symm_apply]))
  have hmid_in : ∀ k j : Fin (2 ^ T.port),
      regVal bound regs' (midReg ((input L_lvl).edges.symm ((base L_lvl).symm (here.1, k), j))) =
        (plan L_lvl N).width ((base L_lvl).symm (here.1, k)) j := fun k j =>
    hmid_val ((input L_lvl).edges.symm ((base L_lvl).symm (here.1, k), j))
      (Or.inr (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]))
  have hmid_tie : ∀ a : RefreshTie (Fin (2 ^ T.port)),
      regVal bound regs' (midReg (planTieArc L_lvl here.1 a)) =
        (plan L_lvl N).blockWidth here.1 a := fun a => by
    rw [blockWidth_eq_planTieArc]
    exact hmid_val _ (planTieArc_incident L_lvl here.1 a)
  have received (s : Fin T.degree ⊕ Fin T.degree) :
      [CompactPiece.materialize bound regs'
        (.recv (rcv.recvOff (finSumFinEquiv s)) (rcv.restoredW (finSumFinEquiv s)))] =
      [recvPiece L_lvl N T.graph v_valid.portOrder v_valid.loopless T.slots v term s] :=
    congrArg (fun p => [p])
      (congrArg₂ Piece.recv (hrecvO_eq (finSumFinEquiv s)) (hrestW_eq (finSumFinEquiv s)))
  have hhalf (side) (k : Fin (2 ^ T.port)) :
      (refreshRecPieces L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots v midReg
        hid rcv (.half side k)).map (CompactPiece.materialize bound regs') =
      [halfPiece L_lvl N T.graph v_valid.portOrder v_valid.loopless T.slots v side k] := by
    dsimp only [refreshRecPieces, halfPiece]
    apply congrArg fun p => [p]
    split
    · exact congrArg₂ Piece.hid (houtOff_eq k) (hmid_out k here.2)
    · exact congrArg₂ Piece.hid (hinOff_eq k)
        (hmid_in k ((arrival L_lvl ((base L_lvl).symm (here.1, k))).symm here.2))
  intro stack
  change (CompactCopyStageSpec.materialize (numberedCatalog label T) bound regs' _).recipe ::
    stack = (RefreshNumbering.refreshData L_lvl N T.graph v_valid.portOrder
      v_valid.loopless T.slots v term O bank).recipe :: stack
  apply congrArg (fun data : CopyStageData => data.recipe :: stack)
  simp only [CompactCopyStageSpec.materialize, RefreshNumbering.refreshData, CopyStageData.mk.injEq]
  refine ⟨hhid_eq, ?_, ?_, ?_⟩
  · unfold refreshFields
    rw [List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => ?_)
    suffices ∀ item : Records (ports := T.graph) (pad := T.degree - (1 + Fintype.card D)) v,
        (refreshRecPieces L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots v midReg
          hid rcv item).map (CompactPiece.materialize bound regs') =
        recordPieces L_lvl N T.graph v_valid.portOrder v_valid.loopless T.slots v term item from
      this (O.order.symm i)
    intro item
    rcases item with ⟨⟩ | side | ⟨side, k⟩ | ⟨side, slot⟩ | ⟨⟨t, j, k⟩, l⟩ | e
    · rfl
    · exact received _
    · exact hhalf side k
    · exact received _
    · simp only [refreshRecPieces, recordPieces, tiePiece, List.map_cons, List.map_nil]
      split_ifs
      · exact hhalf 0 k
      · exact hhalf 1 k
      · exact congrArg (fun p => [p]) (congrArg₂ Piece.recv (houtT_eq j) (hmid_out here.2 j))
      · exact congrArg (fun p => [p]) (congrArg₂ Piece.recv (hincT_eq j)
          (hmid_in here.2 ((arrival L_lvl ((base L_lvl).symm here)).symm j)))
    · exact received _
  · apply congrArg fun m => [m]
    refine compactCopyMapSpec_materialize_eq label hlabel T L_lvl N v_valid.portOrder
      v_valid.loopless v term indexed fg bank bound regs' _ rfl hcop_eq ?_ rfl rfl ?_ rfl ?_
    · rw [List.map_ofFn]
      conv_rhs => rw [← List.ofFn_get (tieEnum T.port), List.map_ofFn]
      exact congrArg List.ofFn (funext hdir_eq)
    · refine ⟨by rw [List.flatMap_ofFn_prod, List.length_ofFn]; rfl, fun a d => ?_⟩
      have hreg := List.getD_flatMap_ofFn (fun a' d' => refWordReg a' (O.dirs.symm d')) 0 a d
      refine (congrArg (regVal bound regs') hreg).trans ?_
      have href' := href a (O.dirs.symm d)
      have hval := regVal_runCompactRegs_of_prefix h0_pref href'.1 href'.2.1
      rw [hval, indexed.payload_eq here.1 (a, O.dirs.symm d)]
      rfl
    · refine ⟨by rw [List.length_ofFn]; rfl, fun q => ?_⟩
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact q.isLt), List.getElem_ofFn]
      exact hmid_tie (O.ties q).1
  · exact congrArg (fun x => [[x]]) (congrArg₂ Piece.hid hzero_eq hhid_eq)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
