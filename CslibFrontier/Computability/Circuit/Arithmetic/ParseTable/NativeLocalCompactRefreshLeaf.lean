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

import CslibFrontier.Foundations.Data.List.RowMajor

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

section Geometric

variable {D : Type} {n p r d₀ pad : ℕ}
  (L_lvl : Level n (2 ^ p) (p + r)) (ports : RotationMap (Fin (2 ^ p)) D)
  (hn : 2 ≤ 2 ^ p) (nl : ∀ v i, ports.neighbor v i ≠ v) (slots : Slot D pad ≃ Fin d₀)

/-- Pure geometric incoming-bundle side at a refresh vertex, definitionally equal to
`RefreshNumbering.incSide L_lvl N ports hn nl slots v` for any network `N`. -/
def refreshIncSide (v : Fin (n * 2 ^ p) × BitString r) : Fin d₀ ⊕ Fin d₀ :=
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
def emitRefreshHidRegs (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (prog : List CompactReg) : RefreshHidRegs p :=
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

theorem emitRefreshHidRegs_prefix (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (prog : List CompactReg) :
    prog <+: (emitRefreshHidRegs L_lvl ports hn nl slots v midReg prog).prog := by
  simp only [emitRefreshHidRegs, emitReg, emitFinRegs, List.append_assoc]
  exact List.prefix_append ..

theorem emitRefreshHidRegs_length (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (prog : List CompactReg) :
    (emitRefreshHidRegs L_lvl ports hn nl slots v midReg prog).prog.length =
      prog.length + refreshHidRegCount p := by
  unfold emitRefreshHidRegs refreshHidRegCount
  simp only [emitFinRegs_length, emitReg, List.length_append, List.length_singleton]
  ring

theorem emitRefreshHidRegs_bounded (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (prog : List CompactReg) {M L B_bits : ℕ}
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
  have hp0 : ∀ g ∈ r0.2, g.Bounded M L B_bits := emitReg_bounded (emitReg_bounded
    (emitReg_bounded (emitReg_bounded hp
      (.sum_ofFn halves fun _ => hmid _))
      (.sum_ofFn halves fun _ => hmid _))
      (.sum_pair pair h1_le h2_le)) (Nat.zero_le _)
  have hp4 : ∀ g ∈ r4.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp0 fun k =>
    .sum_ofFn (k.isLt.le.trans halves) fun _ => hmid _
  have hp5 : ∀ g ∈ r5.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp4 fun k =>
    .sum_cons_ofFn (k.isLt.trans_le halves) h1_le fun _ => hmid _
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
def refreshRestoredReg (power copiesR : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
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
def emitRefreshRecvRegs (res power : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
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

theorem emitRefreshRecvRegs_prefix (res power : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) :
    prog <+: (emitRefreshRecvRegs L_lvl ports hn nl slots res power v midReg
      refWordReg prog).prog := by
  simp only [emitRefreshRecvRegs, emitRegionCopies, emitReg, emitFinRegs, List.append_assoc]
  exact List.prefix_append ..

theorem emitRefreshRecvRegs_length (res power : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) :
    (emitRefreshRecvRegs L_lvl ports hn nl slots res power v midReg refWordReg prog).prog.length =
      prog.length + refreshRecvRegCount p d₀ := by
  unfold emitRefreshRecvRegs emitRegionCopies refreshRecvRegCount
  simp only [emitFinRegs_length, emitReg, List.length_append, List.length_singleton]
  ring

theorem emitRefreshRecvRegs_bounded (res power : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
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
  have hp7 : ∀ g ∈ r7.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _
    (emitRegionCopies_bounded L_lvl res power here.1 midReg prog hp hmid dirs copies)
    fun _ => ⟨hmid _, h6_le, exponent⟩
  have hp8 : ∀ g ∈ r8.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp7 fun s => by
    unfold refreshRestoredReg; dsimp only
    rcases (output L_lvl ports hn nl slots).edges.symm
      ((L_lvl.refresh ports hn nl slots).halfArc v (finSumFinEquiv.symm s)) with ⟨_, ⟨⟩ | _ | _⟩
    · exact .sum_ofFn halves fun _ => hmid _
    · exact ⟨h6_le, exponent, href _ _⟩
    · exact Nat.zero_le _
  have hp9 : ∀ g ∈ r9.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp8 fun s =>
    .sum_ofFn (s.isLt.le.trans wires) fun _ => h8_le _
  have hp10 : ∀ g ∈ r10.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp9 fun j =>
    .sum_cons_ofFn (j.isLt.trans_le halves) (h9_le _) fun _ => hmid _
  have hp11 : ∀ g ∈ r11.2, g.Bounded M L B_bits := emitFinRegs_bounded _ _ hp10 fun j =>
    .sum_cons_ofFn (((arrival L_lvl ((base L_lvl).symm here)).symm j).isLt.trans_le halves)
      (h9_le _) fun _ => hmid _
  exact ⟨hp11, h6_le, h7_le, h8_le, h9_le, h10_le, h11_le⟩

/-! ### Part 3: Full refresh leaf compiler -/

/-- Compact piece list for one immediate refresh record at `v`. -/
def refreshRecPieces (v : Fin (n * 2 ^ p) × BitString r)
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
def buildRefreshOp (anchorIdx : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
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
def compileRefreshLeafAt (res power anchorIdx : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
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

theorem compileRefreshLeafAt_prefix (res power anchorIdx : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (O : RefreshOrders ports pad v)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) :
    prog <+: (compileRefreshLeafAt L_lvl ports hn nl slots res power anchorIdx v O
      midReg refWordReg prog).2 :=
  (emitRefreshHidRegs_prefix ..).trans (emitRefreshRecvRegs_prefix ..)

theorem compileRefreshLeafAt_length (res power anchorIdx : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
    (O : RefreshOrders ports pad v)
    (midReg : Arc n (2 ^ p) (p + r) → ℕ) (refWordReg : Fin (2 ^ p) → D → ℕ)
    (prog : List CompactReg) :
    (compileRefreshLeafAt L_lvl ports hn nl slots res power anchorIdx v O
      midReg refWordReg prog).2.length = prog.length + refreshLeafRegCount p d₀ := by
  unfold compileRefreshLeafAt refreshLeafRegCount
  dsimp only
  rw [emitRefreshRecvRegs_length, emitRefreshHidRegs_length, Nat.add_assoc]

theorem buildRefreshOp_bounded (anchorIdx : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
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
    match O.order.symm i with
    | .localMap => simp [refreshRecPieces]
    | .bundle _ | .restored _ _ | .arc _ => simp [refreshRecPieces, h1, hrecvO, hrestW]
    | .half side _ =>
      by_cases hs : side = 0 <;> simp [refreshRecPieces, hs, h1, houtOff, hinOff, hmid]
    | .tie (t, _, _) l =>
      by_cases hl : l.val = 0 <;> by_cases ht : t = 0 <;>
        simp [refreshRecPieces, hl, ht, h1, houtOff, hinOff, houtT, hincT, hmid]
  · exact ⟨(Fin.isLt _).le.trans hM_2p, hcop, hL_tEnum, hdir, hM_anc, hL_inc, fun _ => hidx _,
      hL_dir, fun _ => href _ _, hL_tie, fun _ => hidx _, hL_tie, fun _ => hmid _⟩

theorem compileRefreshLeafAt_bounded (res power anchorIdx : ℕ) (v : Fin (n * 2 ^ p) × BitString r)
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
  unfold compileRefreshLeafAt; extract_lets hid rcv
  obtain ⟨hidRegs, hidden, zero, outOff, inOff⟩ :=
    emitRefreshHidRegs_bounded L_lvl ports hn nl slots v midReg prog hp hmid
      (max_le entries ((Nat.add_le_add_right Nat.one_le_two_pow 1).trans entries))
      (Nat.le_of_add_right_le total)
  obtain ⟨recvRegs, count, dirs, restored, offsets, outTie, inTie⟩ :=
    emitRefreshRecvRegs_bounded L_lvl ports hn nl slots res power v midReg refWordReg
      hid.prog hidRegs hmid href (max_le entries (max_le wires (le_of_max_le_left hLop)))
      (max_le (by rw [emitRefreshHidRegs_length]; exact total) (max_le copies exponent))
  exact ⟨recvRegs, buildRefreshOp_bounded L_lvl ports hn nl slots anchorIdx v O midReg refWordReg
    hid rcv hmid href hidden zero outOff inOff count dirs restored offsets outTie inTie hLop hMop⟩

end Geometric

/-! ### Part 4: Exact soundness of `compileRefreshLeafAt` -/

/-- Soundness of the hidden-wire register bundle. -/
theorem emitRefreshHidRegs_sound {K D : Type} [Field K]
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
  have hmid_out (k j : Fin (2 ^ p)) :
      RegHolds bound halo prog (midReg ((input L_lvl).edges.symm ((here.1, k), j)))
        ((plan L_lvl N).width (here.1, k) j) ∧ (plan L_lvl N).width (here.1, k) j ≤ Wmax := by
    have h := hmid ((input L_lvl).edges.symm ((here.1, k), j))
    rw [Equiv.apply_symm_apply] at h
    have h' := h (.inl rfl)
    exact ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩
  have hmid_in (k j : Fin (2 ^ p)) :
      RegHolds bound halo prog
        (midReg ((input L_lvl).edges.symm ((base L_lvl).symm (here.1, k), j)))
        ((plan L_lvl N).width ((base L_lvl).symm (here.1, k)) j) ∧
      (plan L_lvl N).width ((base L_lvl).symm (here.1, k)) j ≤ Wmax := by
    have h := hmid ((input L_lvl).edges.symm ((base L_lvl).symm (here.1, k), j))
    rw [Equiv.apply_symm_apply] at h
    have h' := h (.inr (by rw [Equiv.apply_symm_apply]))
    exact ⟨⟨h'.1, h'.2.1⟩, h'.2.2⟩
  have houtSum_le : (∑ k, outHalfWidth L_lvl N ports hn nl slots v k) ≤ 2 ^ p * Wmax := by
    calc _ ≤ ∑ _ : Fin (2 ^ p), Wmax := Finset.sum_le_sum fun k _ => (hmid_out k here.2).2
      _ = 2 ^ p * Wmax := by simp
  have hinSum_le : (∑ k, inHalfWidth L_lvl N ports hn nl slots v k) ≤ 2 ^ p * Wmax := by
    calc _ ≤ ∑ _ : Fin (2 ^ p), Wmax := Finset.sum_le_sum fun k _ => (hmid_in k _).2
      _ = 2 ^ p * Wmax := by simp
  have hhid_le : hiddenWidth L_lvl N ports hn nl slots v ≤ bound := by unfold hiddenWidth; omega
  unfold emitRefreshHidRegs at hpref ⊢
  extract_lets outHalfW inHalfW r1 r2 r3 r0 r4 r5 at hpref
  have hr1 : RegHolds bound halo r1.2 r1.1 (∑ k, outHalfWidth L_lvl N ports hn nl slots v k) :=
    .emitReg_sum_ofFn (fun k => (hmid_out k here.2).1) ((Nat.le_add_right ..).trans hhid_le)
  have hr2 : RegHolds bound halo r2.2 r2.1 (∑ k, inHalfWidth L_lvl N ports hn nl slots v k) :=
    .emitReg_sum_ofFn (fun k => (hmid_in k _).1.mono (emitReg_prefix ..))
      ((Nat.le_add_left ..).trans hhid_le)
  have hr3 : RegHolds bound halo r3.2 r3.1 (hiddenWidth L_lvl N ports hn nl slots v) :=
    .emitReg_sum_pair (hr1.mono (emitReg_prefix ..)) hr2 hhid_le
  have hr0 : RegHolds bound halo r0.2 r0.1 0 := .emitReg_const (Nat.zero_le _)
  have hp00 : prog <+: r0.2 :=
    ((emitReg_prefix ..).trans (emitReg_prefix ..)).trans
      ((emitReg_prefix ..).trans (emitReg_prefix ..))
  have hr4 (k) : RegHolds bound halo r4.2 (r4.1 k)
      (Packing.offset (outHalfWidth L_lvl N ports hn nl slots v) id k) :=
    ⟨emitFinRegs_lt .., getD_runCompactRegs_offsets outHalfW _
      (fun k' => (hmid_out k' here.2).1.mono hp00) (houtSum_le.trans (by omega)) k⟩
  have hr5 (k) : RegHolds bound halo r5.2 (r5.1 k)
      ((∑ k', outHalfWidth L_lvl N ports hn nl slots v k') +
        Packing.offset (inHalfWidth L_lvl N ports hn nl slots v) id k) :=
    ⟨emitFinRegs_lt .., getD_runCompactRegs_offsetsFrom r1.1 inHalfW _ id
      (((emitReg_prefix ..).trans (emitReg_prefix ..)).trans
        ((emitReg_prefix ..).trans (emitFinRegs_prefix ..)))
      (hp00.trans (emitFinRegs_prefix ..)) hr1.1 hr1.2 (fun k' => (hmid_in k' _).1) hhid_le k⟩
  have h4' : r4.2 <+: prog' := (emitFinRegs_prefix ..).trans hpref
  have h0' : r0.2 <+: prog' := (emitFinRegs_prefix ..).trans h4'
  exact ⟨hr3.regVal ((emitReg_prefix ..).trans h0'), hr0.regVal h0',
    fun k => (hr4 k).regVal h4', fun k => (hr5 k).regVal hpref⟩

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
  have hbundle (vp : (Fin n × BitString r) × Fin (2 ^ T.port))
      (hv : vp = here ∨ base L_lvl vp = here) (k : Fin (2 ^ T.port)) := by
    have h := hmid ((input L_lvl).edges.symm (vp, k))
    rw [Equiv.apply_symm_apply] at h
    exact h (hv.imp (congrArg Prod.fst) (congrArg Prod.fst))
  have hbundleSum (vp : (Fin n × BitString r) × Fin (2 ^ T.port))
      (hv : vp = here ∨ base L_lvl vp = here) : ∑ k, (plan L_lvl N).width vp k ≤ U := by
    calc _ ≤ ∑ _ : Fin (2 ^ T.port), Wmax := Finset.sum_le_sum fun k _ => (hbundle vp hv k).2.2
      _ = 2 ^ T.port * Wmax := by simp
      _ ≤ U := by omega
  unfold emitRefreshRecvRegs at hpref ⊢
  extract_lets r6 r7 r8 r9 r10 r11 at hpref
  have hr6 : RegHolds bound halo r6.2 r6.1 (term.template here.1).copies :=
    ⟨emitReg_lt .., by
      rw [← indexed.copies_eq here.1]
      exact emitRegionCopies_sound L_lvl N T.resolution T.power here.1 midReg hmid_tie
        (hW_U.trans hU_le)⟩
  have hr7 (idx : Fin (tieEnum T.port).length) :
      RegHolds bound halo r7.2 (r7.1 idx) (dir here.1 ((tieEnum T.port)[idx])).val := by
    rw [hdir, blockWidth_eq_planTieArc]
    exact RegHolds.emitFinRegs_gridDir
      (fun i => let ht := hmid_tie ((tieEnum T.port)[i])
        RegHolds.mono (emitReg_prefix ..) ⟨ht.1, ht.2.1⟩)
      (fun _ => hr6)
      (fun i => by
        rw [← blockWidth_eq_planTieArc, ← hdir]
        exact (Nat.le_of_lt_succ (dir here.1 ((tieEnum T.port)[i])).isLt).trans
          ((by omega : T.resolution ≤ U).trans hU_le)) idx
  have hp07 : prog <+: r7.2 := (emitReg_prefix ..).trans (emitFinRegs_prefix ..)
  let widths := levelRecWidth next v (restoredWidth L_lvl N T.graph v_valid.portOrder
    v_valid.loopless T.slots term)
  have hrest (s : Fin (T.degree + T.degree)) :
      widths s ≤ U ∧ ∀ rs : List ℕ,
        (∀ k < r7.2.length, rs.getD k 0 = (runCompactRegs bound halo r7.2).getD k 0) →
        (refreshRestoredReg L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots T.power
          r6.1 v midReg refWordReg s).evalRaw halo rs = widths s := by
    unfold widths levelRecWidth restoredWidth refreshRestoredReg; dsimp only
    have hinc := halfArc_incident_region L_lvl T.graph v_valid.portOrder v_valid.loopless
      T.slots v (finSumFinEquiv.symm s)
    cases ha : (output L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots).edges.symm
        ((L_lvl.refresh T.graph v_valid.portOrder v_valid.loopless T.slots).halfArc v
          (finSumFinEquiv.symm s)) with
    | mk vp sl =>
      dsimp only at hinc; rw [ha] at hinc
      rcases sl with ⟨⟩ | dir' | pad'
      · exact ⟨hbundleSum vp hinc, fun _ hrs => CompactReg.evalRaw_sum_ofFn fun k =>
          let h := hbundle vp hinc k; getD_of_prefix_agreement hrs hp07 h.1 h.2.1⟩
      · have hvp : vp.1 = here.1 := hinc.elim (congrArg Prod.fst)
          (fun h => by simpa [PortRefresh.route] using congrArg Prod.fst h)
        have href' := href vp.2 dir'
        change term.width vp.1 (vp.2, dir') ≤ U ∧
          ∀ rs : List ℕ, _ → _ = term.width vp.1 (vp.2, dir')
        rw [hvp, term.width_eq_indexed indexed here.1 (vp.2, dir')]
        refine ⟨(Nat.add_le_add (Nat.mul_le_mul_right T.power hcop) href'.2.2).trans (by omega),
          fun _ hrs => ?_⟩
        simp only [CompactReg.evalRaw]
        rw [getD_of_prefix_agreement hrs (emitFinRegs_prefix ..) hr6.1 hr6.2,
          getD_of_prefix_agreement hrs hp07 href'.1 href'.2.1, ← indexed.copies_eq here.1]
      · exact ⟨Nat.zero_le _, fun _ _ => rfl⟩
  have hr8 (s) : RegHolds bound halo r8.2 (r8.1 s) (widths s) :=
    .of_emitFinRegs _ widths (fun s => (hrest s).2) (fun s => (hrest s).1.trans hU_le) s
  have hrecvSum_le : ∑ s, widths s ≤ (T.degree + T.degree) * U := by
    calc _ ≤ ∑ _ : Fin (T.degree + T.degree), U := Finset.sum_le_sum fun s _ => (hrest s).1
      _ = _ := by simp
  have htie_le (side : Fin T.degree ⊕ Fin T.degree) :
      Packing.offset widths id (finSumFinEquiv side) + U ≤ bound := by
    refine (Nat.add_le_add_right (((Nat.le_add_right ..).trans
      (Packing.offset_add_le_sum _ id _)).trans hrecvSum_le) _).trans ?_
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right U (by omega)).trans hbd
  have hr9 (s) : RegHolds bound halo r9.2 (r9.1 s) (Packing.offset widths id s) :=
    ⟨emitFinRegs_lt .., getD_runCompactRegs_offsets r8.1 widths hr8
      (hrecvSum_le.trans ((Nat.mul_le_mul_right U (by omega)).trans hbd)) s⟩
  have hp09 : prog <+: r9.2 := (hp07.trans (emitFinRegs_prefix ..)).trans (emitFinRegs_prefix ..)
  have hties {q : List CompactReg} (hq : r9.2 <+: q) (side : Fin T.degree ⊕ Fin T.degree)
      (vp : (Fin n × BitString r) × Fin (2 ^ T.port)) (hv : vp = here ∨ base L_lvl vp = here)
      (order : Fin (2 ^ T.port) → Fin (2 ^ T.port)) :=
    getD_runCompactRegs_offsetsFrom (r9.1 (finSumFinEquiv side))
      (fun k => midReg ((input L_lvl).edges.symm (vp, k))) ((plan L_lvl N).width vp) order
      hq (hp09.trans hq) (hr9 _).1 (hr9 _).2
      (fun k => ⟨(hbundle vp hv k).1, (hbundle vp hv k).2.1⟩)
      ((Nat.add_le_add_left (hbundleSum vp hv) _).trans (htie_le side))
  have hr10 (j) : RegHolds bound halo r10.2 (r10.1 j) _ :=
    ⟨emitFinRegs_lt .., hties (List.prefix_refl r9.2)
      (outSide L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots v) here (.inl rfl) id j⟩
  have hr11 (j) : RegHolds bound halo r11.2 (r11.1 j) _ :=
    ⟨emitFinRegs_lt .., hties (emitFinRegs_prefix ..)
      (refreshIncSide L_lvl T.graph v_valid.portOrder v_valid.loopless T.slots v)
      ((base L_lvl).symm here) (.inr (Equiv.apply_symm_apply ..))
      (arrival L_lvl ((base L_lvl).symm here)).symm j⟩
  have h10' : r10.2 <+: prog' := (emitFinRegs_prefix ..).trans hpref
  have h9' : r9.2 <+: prog' := (emitFinRegs_prefix ..).trans h10'
  have h8' : r8.2 <+: prog' := (emitFinRegs_prefix ..).trans h9'
  have h7' : r7.2 <+: prog' := (emitFinRegs_prefix ..).trans h8'
  exact ⟨hr6.regVal ((emitFinRegs_prefix ..).trans h7'), fun i => (hr7 i).getD h7',
    fun s => (hr8 s).regVal h8', fun s => (hr9 s).regVal h9',
    fun j => (hr10 j).regVal h10', fun j => (hr11 j).regVal hpref⟩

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
  have hmid_val (a)
      (ha : ((input L_lvl).edges a).1.1 = here.1 ∨
        (base L_lvl ((input L_lvl).edges a).1).1 = here.1) :
      regVal bound regs' (midReg a) = N.width a :=
    let h := hmid a ha; regVal_runCompactRegs_of_prefix h0_pref h.1 h.2.1
  have hmid_out (k j : Fin (2 ^ T.port)) :
      regVal bound regs' (midReg ((input L_lvl).edges.symm ((here.1, k), j))) =
        (plan L_lvl N).width (here.1, k) j := hmid_val _ (by simp)
  have hmid_in (k j : Fin (2 ^ T.port)) :
      regVal bound regs' (midReg ((input L_lvl).edges.symm ((base L_lvl).symm (here.1, k), j))) =
        (plan L_lvl N).width ((base L_lvl).symm (here.1, k)) j := hmid_val _ (by simp)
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
    match item with
    | .localMap => rfl
    | .bundle _ | .restored _ _ | .arc _ => exact received _
    | .half side k => exact hhalf side k
    | .tie (t, j, k) l =>
      simp only [refreshRecPieces, recordPieces, tiePiece, List.map_cons, List.map_nil]
      split_ifs
      · exact hhalf 0 k
      · exact hhalf 1 k
      · exact congrArg (fun p => [p]) (congrArg₂ Piece.recv (houtT_eq j) (hmid_out here.2 j))
      · exact congrArg (fun p => [p]) (congrArg₂ Piece.recv (hincT_eq j)
          (hmid_in here.2 ((arrival L_lvl ((base L_lvl).symm here)).symm j)))
  · apply congrArg fun m => [m]
    refine compactCopyMapSpec_materialize_eq label hlabel T L_lvl N v_valid.portOrder
      v_valid.loopless v term indexed fg bank bound regs' _ rfl hcop_eq ?_ rfl rfl ?_ rfl ?_
    · rw [List.map_ofFn]
      conv_rhs => rw [← List.ofFn_get (tieEnum T.port), List.map_ofFn]
      exact congrArg List.ofFn (funext hdir_eq)
    · refine ⟨by rw [List.flatMap_ofFn_prod, List.length_ofFn]; rfl, fun a d => ?_⟩
      refine (congrArg (regVal bound regs')
        (List.getD_flatMap_ofFn (fun a' d' => refWordReg a' (O.dirs.symm d')) 0 a d)).trans ?_
      have href' := href a (O.dirs.symm d)
      rw [regVal_runCompactRegs_of_prefix h0_pref href'.1 href'.2.1,
        indexed.payload_eq here.1 (a, O.dirs.symm d)]
      rfl
    · refine ⟨by rw [List.length_ofFn]; rfl, fun q => ?_⟩
      dsimp only
      have hq : q.val < O.tieCount := q.isLt
      rw [getD_ofFn _ _ hq, blockWidth_eq_planTieArc]
      exact hmid_val _ (planTieArc_incident L_lvl here.1 (O.ties q).1)
  · exact congrArg (fun x => [[x]]) (congrArg₂ Piece.hid hzero_eq hhid_eq)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
