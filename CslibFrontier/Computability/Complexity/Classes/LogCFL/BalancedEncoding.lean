/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.BalancedCircuit
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.DoubleCounting
public import CslibFrontier.Computability.Machines.AuxPDA.SurfaceRadix
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Ring

/-!
# Arithmetic decoding and logspace oracles for `balancedCircuitFin`

This module provides pure binary-natural arithmetic routines matching the `Fin N` gate indexing
`Cslib.Circuits.Boolean.balancedGateEquivFin S R` of `BalancedCircuit.lean`, together with native
`ComputableInSpaceWithOutput` certificates linear in the encoded query parameters:

* `gateLayer`: layer index of gate `g < balancedGateCount S R`.
* `gateKindTag`, `gateChild1`, `gateChild2`: gate kind (`0` = true leaf, `1` = unary AND,
  `2` = binary AND, `3` = OR) and child gate indices for AND gates.
* `orChildQuery1`, `orChildQuery2`, `orChildBool`: the at-most-two input-bit query indices and
  Boolean child-relation predicate for OR gates of the `AuxPDA` balanced contraction circuit.

This is internal uniform-circuit infrastructure for
LogCFL uniformity circuits.
-/

public section

namespace Cslib.Complexity.LogCFL.BalancedEncoding

open Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.AuxPDA.SurfaceRadix
open _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput

/-! ### Exact block offsets and mixed-radix packing for `balancedGateEquivFin` -/

/-- Square `S * S` used by `balancedGateEquivFin`. -/
@[expose] def bS2 (S : ℕ) : ℕ := S * S

/-- Fourth power `(S * S) * (S * S)` used by `balancedGateEquivFin`. -/
@[expose] def bS4 (S : ℕ) : ℕ := bS2 S * bS2 S

/-- Fifth power `((S * S) * (S * S)) * S` used by `balancedGateEquivFin`. -/
@[expose] def bS5 (S : ℕ) : ℕ := bS4 S * S

/-- Sixth power `((S * S) * (S * S)) * (S * S)` used by `balancedGateEquivFin`. -/
@[expose] def bS6 (S : ℕ) : ℕ := bS4 S * bS2 S

/-- Start index of the `orP` block (`2`). -/
@[expose] def bOffOrP : ℕ := 2

/-- Start index of the `orQ` block. -/
@[expose] def bOffOrQ (S R : ℕ) : ℕ := 2 + (R + 1) * bS2 S

/-- Start index of the `andPPlug` block. -/
@[expose] def bOffAndPPlug (S R : ℕ) : ℕ := bOffOrQ S R + (R + 1) * bS4 S

/-- Start index of the `andQComp` block. -/
@[expose] def bOffAndQComp (S R : ℕ) : ℕ := bOffAndPPlug S R + R * bS4 S

/-- Start index of the `andQLeft` block. -/
@[expose] def bOffAndQLeft (S R : ℕ) : ℕ := bOffAndQComp S R + R * bS6 S

/-- Start index of the `andQRight` block. -/
@[expose] def bOffAndQRight (S R : ℕ) : ℕ := bOffAndQLeft S R + R * bS5 S

/-- Start index of the `andAccept` block. -/
@[expose] def bOffAndAccept (S R : ℕ) : ℕ := bOffAndQRight S R + R * bS5 S

/-- Index of the unique output gate (`balancedGateCount S R - 1`). -/
@[expose] def bOffOutput (S R : ℕ) : ℕ := bOffAndAccept S R + S

theorem balancedGateCount_eq_bOffOutput_succ (S R : ℕ) :
    balancedGateCount S R = bOffOutput S R + 1 := rfl

/-- Row-major pair packing matching `finProdFinEquiv` on `Fin S × Fin S`. -/
@[expose] def pack2 (S u v : ℕ) : ℕ := S * u + v

/-- Row-major 4-tuple packing matching `fin4` in `balancedGateEquivFin`. -/
@[expose] def pack4 (S u v x y : ℕ) : ℕ := bS2 S * pack2 S u v + pack2 S x y

/-- Row-major 5-tuple packing matching `fin5` in `balancedGateEquivFin`. -/
@[expose] def pack5 (S u w v x y : ℕ) : ℕ := S * pack4 S u w v x + y

/-- Row-major 6-tuple packing matching `fin6` in `balancedGateEquivFin`. -/
@[expose] def pack6 (S u v a b x y : ℕ) : ℕ := bS2 S * pack4 S u v a b + pack2 S x y

/-- Gate index of `.orP r u v`. -/
@[expose] def encOrP (S r u v : ℕ) : ℕ := bOffOrP + bS2 S * r + pack2 S u v

/-- Gate index of `.orQ r u v x y`. -/
@[expose] def encOrQ (S R r u v x y : ℕ) : ℕ := bOffOrQ S R + bS4 S * r + pack4 S u v x y

private lemma pack2_lt {S u v : ℕ} (hu : u < S) (hv : v < S) : pack2 S u v < bS2 S :=
  Nat.mul_add_lt_mul_of_lt_of_lt hu hv

private lemma pack4_lt {S u v x y : ℕ} (hu : u < S) (hv : v < S) (hx : x < S) (hy : y < S) :
    pack4 S u v x y < bS4 S :=
  Nat.mul_add_lt_mul_of_lt_of_lt (pack2_lt hu hv) (pack2_lt hx hy)

private lemma pack5_lt {S u w v x y : ℕ}
    (hu : u < S) (hw : w < S) (hv : v < S) (hx : x < S) (hy : y < S) :
    pack5 S u w v x y < bS5 S :=
  Nat.mul_add_lt_mul_of_lt_of_lt (pack4_lt hu hw hv hx) hy

private lemma pack6_lt {S u v a b x y : ℕ}
    (hu : u < S) (hv : v < S) (ha : a < S) (hb : b < S) (hx : x < S) (hy : y < S) :
    pack6 S u v a b x y < bS6 S :=
  Nat.mul_add_lt_mul_of_lt_of_lt (pack4_lt hu hv ha hb) (pack2_lt hx hy)

private lemma div_pack_eq {m r p : ℕ} (hp : p < m) : (m * r + p) / m = r := by
  rw [Nat.mul_add_div (Nat.zero_lt_of_lt hp), Nat.div_eq_of_lt hp, add_zero]

private lemma mod_pack_eq {m r p : ℕ} (hp : p < m) : (m * r + p) % m = p := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp]

private lemma block_sub_div {off stride r p : ℕ} (hp : p < stride) :
    (off + stride * r + p - off) / stride = r := by
  rw [Nat.add_assoc, Nat.add_sub_cancel_left, div_pack_eq hp]

private lemma block_sub_mod {off stride r p : ℕ} (hp : p < stride) :
    (off + stride * r + p - off) % stride = p := by
  rw [Nat.add_assoc, Nat.add_sub_cancel_left, mod_pack_eq hp]

/-- Exact `Nat` index of every `BalancedGate (Fin S) R` under `balancedGateEquivFin S R`. -/
theorem balancedGateEquivFin_val (S R : ℕ) (g : BalancedGate (Fin S) R) :
    (balancedGateEquivFin S R g).val =
      match g with
      | .leafTrue => 0
      | .andTrue => 1
      | .orP r u v => encOrP S r.val u.val v.val
      | .orQ r u v x y => encOrQ S R r.val u.val v.val x.val y.val
      | .andPPlug r u v x y => bOffAndPPlug S R + bS4 S * r.val + pack4 S u.val v.val x.val y.val
      | .andQComp r u v a b x y =>
          bOffAndQComp S R + bS6 S * r.val + pack6 S u.val v.val a.val b.val x.val y.val
      | .andQLeft r u w v x y =>
          bOffAndQLeft S R + bS5 S * r.val + pack5 S u.val w.val v.val x.val y.val
      | .andQRight r u w v x y =>
          bOffAndQRight S R + bS5 S * r.val + pack5 S u.val w.val v.val x.val y.val
      | .andAccept v => bOffAndAccept S R + v.val
      | .output => bOffOutput S R := by
  cases g with
  | leafTrue => rfl
  | andTrue => rfl
  | orP r u v =>
    change 2 + ((v.val + S * u.val) + bS2 S * r.val) = _
    unfold encOrP bOffOrP pack2; ring
  | orQ r u v x y =>
    change bOffOrQ S R + (((y.val + S * x.val) + bS2 S * (v.val + S * u.val)) + bS4 S * r.val) = _
    unfold encOrQ pack4 pack2; ring
  | andPPlug r u v x y =>
    change bOffAndPPlug S R +
      (((y.val + S * x.val) + bS2 S * (v.val + S * u.val)) + bS4 S * r.val) = _
    unfold pack4 pack2; ring
  | andQComp r u v a b x y =>
    change bOffAndQComp S R +
      (((y.val + S * x.val) + bS2 S * ((b.val + S * a.val) + bS2 S * (v.val + S * u.val))) +
        bS6 S * r.val) = _
    unfold pack6 pack4 pack2; ring
  | andQLeft r u w v x y =>
    change bOffAndQLeft S R +
      ((y.val + S * ((x.val + S * v.val) + bS2 S * (w.val + S * u.val))) + bS5 S * r.val) = _
    unfold pack5 pack4 pack2; ring
  | andQRight r u w v x y =>
    change bOffAndQRight S R +
      ((y.val + S * ((x.val + S * v.val) + bS2 S * (w.val + S * u.val))) + bS5 S * r.val) = _
    unfold pack5 pack4 pack2; ring
  | andAccept v => rfl
  | output => exact Nat.add_zero _

theorem balancedGateEquivFin_leafTrue (S R : ℕ) :
    (balancedGateEquivFin S R .leafTrue).val = 0 :=
  balancedGateEquivFin_val S R .leafTrue

theorem balancedGateEquivFin_andTrue (S R : ℕ) :
    (balancedGateEquivFin S R .andTrue).val = 1 :=
  balancedGateEquivFin_val S R .andTrue

theorem balancedOutputGate_val (S R : ℕ) :
    (balancedOutputGate S R).val = bOffOutput S R :=
  balancedGateEquivFin_val S R .output

/-! ### Arithmetic circuit queries (`layer`, `kind`, `orChild`) -/

/-- Layer index of gate `g < balancedGateCount S R` in `balancedCircuitFin`. -/
@[expose] def gateLayer (S R g : ℕ) : ℕ :=
  if g = 0 then 0
  else if g = 1 then 1
  else if g < bOffOrQ S R then 2 * ((g - bOffOrP) / bS2 S) + 2
  else if g < bOffAndPPlug S R then 2 * ((g - bOffOrQ S R) / bS4 S) + 2
  else if g < bOffAndQComp S R then 2 * ((g - bOffAndPPlug S R) / bS4 S) + 3
  else if g < bOffAndQLeft S R then 2 * ((g - bOffAndQComp S R) / bS6 S) + 3
  else if g < bOffAndQRight S R then 2 * ((g - bOffAndQLeft S R) / bS5 S) + 3
  else if g < bOffAndAccept S R then 2 * ((g - bOffAndQRight S R) / bS5 S) + 3
  else if g < bOffOutput S R then 2 * R + 3
  else 2 * R + 4

/-- Gate kind tag: `0` = true leaf, `1` = unary AND, `2` = binary AND, `3` = OR gate. -/
@[expose] def gateKindTag (S R g : ℕ) : ℕ :=
  if g = 0 then 0
  else if g = 1 then 1
  else if g < bOffAndPPlug S R then 3
  else if g < bOffAndAccept S R then 2
  else if g < bOffOutput S R then 1
  else 3

/-- First (or sole) child gate index of an AND gate `g` (`0` on non-AND gates). -/
@[expose] def gateChild1 (S R startSurf g : ℕ) : ℕ :=
  if g = 1 then 0
  else if bOffAndPPlug S R ≤ g ∧ g < bOffAndQComp S R then
    let d := g - bOffAndPPlug S R
    let r := d / bS4 S
    let p := d % bS4 S
    bOffOrQ S R + bS4 S * r + p
  else if bOffAndQComp S R ≤ g ∧ g < bOffAndQLeft S R then
    let d := g - bOffAndQComp S R
    let r := d / bS6 S
    let p := d % bS6 S
    let uvab := p / bS2 S
    bOffOrQ S R + bS4 S * r + uvab
  else if bOffAndQLeft S R ≤ g ∧ g < bOffAndQRight S R then
    let d := g - bOffAndQLeft S R
    let r := d / bS5 S
    let p := d % bS5 S
    let uwvx := p / S
    let uw := uwvx / bS2 S
    bOffOrP + bS2 S * r + uw
  else if bOffAndQRight S R ≤ g ∧ g < bOffAndAccept S R then
    let d := g - bOffAndQRight S R
    let r := d / bS5 S
    let p := d % bS5 S
    let uwvx := p / S
    let y := p % S
    let uw := uwvx / bS2 S
    let vx := uwvx % bS2 S
    let x := vx % S
    bOffOrQ S R + bS4 S * r + (bS2 S * uw + (S * x + y))
  else if bOffAndAccept S R ≤ g ∧ g < bOffOutput S R then
    let v := g - bOffAndAccept S R
    encOrP S R startSurf v
  else 0

/-- Second child gate index of a binary AND gate `g` (`0` on non-binary gates). -/
@[expose] def gateChild2 (S R g : ℕ) : ℕ :=
  if bOffAndPPlug S R ≤ g ∧ g < bOffAndQComp S R then
    let d := g - bOffAndPPlug S R
    let r := d / bS4 S
    let p := d % bS4 S
    let xy := p % bS2 S
    bOffOrP + bS2 S * r + xy
  else if bOffAndQComp S R ≤ g ∧ g < bOffAndQLeft S R then
    let d := g - bOffAndQComp S R
    let r := d / bS6 S
    let p := d % bS6 S
    let uvab := p / bS2 S
    let ab := uvab % bS2 S
    let xy := p % bS2 S
    bOffOrQ S R + bS4 S * r + (bS2 S * ab + xy)
  else if bOffAndQLeft S R ≤ g ∧ g < bOffAndQRight S R then
    let d := g - bOffAndQLeft S R
    let r := d / bS5 S
    let p := d % bS5 S
    let uwvx := p / S
    let y := p % S
    let uw := uwvx / bS2 S
    let vx := uwvx % bS2 S
    let w := uw % S
    let v := vx / S
    let x := vx % S
    bOffOrQ S R + bS4 S * r + (bS2 S * (S * w + v) + (S * x + y))
  else if bOffAndQRight S R ≤ g ∧ g < bOffAndAccept S R then
    let d := g - bOffAndQRight S R
    let r := d / bS5 S
    let p := d % bS5 S
    let uwvx := p / S
    let uw := uwvx / bS2 S
    let vx := uwvx % bS2 S
    let w := uw % S
    let v := vx / S
    bOffOrP + bS2 S * r + (S * w + v)
  else 0

/-- First input-bit query index needed to evaluate `orChild g c` (`0` when no query is needed). -/
@[expose] noncomputable def orChildQuery1 {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State'] (S R n s g : ℕ) : ℕ :=
  if bOffOrP ≤ g ∧ g < bOffOrQ S R then
    let d := g - bOffOrP
    let u := (d % bS2 S) / S
    surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s u
  else if bOffOrQ S R ≤ g ∧ g < bOffAndPPlug S R then
    let d := g - bOffOrQ S R
    let p := d % bS4 S
    let u := (p / bS2 S) / S
    surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s u
  else 0

/-- Second input-bit query index needed to evaluate `orChild g c` (used only by `orQ 0` pushPop). -/
@[expose] noncomputable def orChildQuery2 {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State'] (S R n s g : ℕ) : ℕ :=
  if bOffOrQ S R ≤ g ∧ g < bOffAndPPlug S R then
    let d := g - bOffOrQ S R
    let p := d % bS4 S
    let y := (p % bS2 S) % S
    surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s y
  else 0

/-- Boolean child predicate for `balancedCircuitFin` OR gates given input bits `(b1, b2)` at
`orChildQuery1` and `orChildQuery2`. -/
@[expose] noncomputable def orChildBool {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State']
    (M' : AuxPDA k Bool StackSym State') (S R n s g c : ℕ) (b1 b2 : Bool) : Bool :=
  if bOffOrP ≤ g ∧ g < bOffOrQ S R then
    let d := g - bOffOrP
    let r := d / bS2 S
    let uv := d % bS2 S
    let u := uv / S
    let v := uv % S
    if r = 0 then
      decide (c = 1) && (decide (u = v) || staySurfBool M' n s u v b1)
    else
      decide (bOffAndPPlug S R ≤ c ∧ c < bOffAndQComp S R) &&
        let dc := c - bOffAndPPlug S R
        let rc := dc / bS4 S
        let uvc := (dc % bS4 S) / bS2 S
        decide (rc + 1 = r ∧ uvc = uv)
  else if bOffOrQ S R ≤ g ∧ g < bOffAndPPlug S R then
    let d := g - bOffOrQ S R
    let r := d / bS4 S
    let p := d % bS4 S
    let uv := p / bS2 S
    let xy := p % bS2 S
    let u := uv / S
    let v := uv % S
    let x := xy / S
    let y := xy % S
    if r = 0 then
      decide (c = 1) && ((decide (u = x) && decide (v = y)) || pushPopSurfBool M' n s u x y v b1 b2)
    else if bOffAndQComp S R ≤ c ∧ c < bOffAndQLeft S R then
      let dc := c - bOffAndQComp S R
      let rc := dc / bS6 S
      let pc := dc % bS6 S
      let uvc := (pc / bS2 S) / bS2 S
      let xyc := pc % bS2 S
      decide (rc + 1 = r ∧ uvc = uv ∧ xyc = xy)
    else if bOffAndQLeft S R ≤ c ∧ c < bOffAndQRight S R then
      let dc := c - bOffAndQLeft S R
      let rc := dc / bS5 S
      let pc := dc % bS5 S
      let uwvx := pc / S
      let yc := pc % S
      let uc := (uwvx / bS2 S) / S
      let vxc := uwvx % bS2 S
      let vc := vxc / S
      let xc := vxc % S
      decide (rc + 1 = r ∧ uc = u ∧ vc = v ∧ xc = x ∧ yc = y)
    else if bOffAndQRight S R ≤ c ∧ c < bOffAndAccept S R then
      let dc := c - bOffAndQRight S R
      let rc := dc / bS5 S
      let pc := dc % bS5 S
      let uwvx := pc / S
      let yc := pc % S
      let uc := (uwvx / bS2 S) / S
      let vxc := uwvx % bS2 S
      let vc := vxc / S
      let xc := vxc % S
      decide (rc + 1 = r ∧ uc = u ∧ vc = v ∧ xc = x ∧ yc = y)
    else false
  else if g = bOffOutput S R then
    decide (bOffAndAccept S R ≤ c ∧ c < bOffOutput S R) &&
      acceptSurfBool (k := k) (StackSym := StackSym) (State' := State') n s (c - bOffAndAccept S R)
  else false

/-! ### Exact agreement with `balancedCircuitFin` -/

section Agreement

private lemma off_mono (S R : ℕ) :
    2 = bOffOrP ∧
    bOffOrP ≤ bOffOrQ S R ∧
    bOffOrQ S R ≤ bOffAndPPlug S R ∧
    bOffAndPPlug S R ≤ bOffAndQComp S R ∧
    bOffAndQComp S R ≤ bOffAndQLeft S R ∧
    bOffAndQLeft S R ≤ bOffAndQRight S R ∧
    bOffAndQRight S R ≤ bOffAndAccept S R ∧
    bOffAndAccept S R ≤ bOffOutput S R := by
  unfold bOffOrP bOffOrQ bOffAndPPlug bOffAndQComp bOffAndQLeft bOffAndQRight bOffAndAccept
    bOffOutput
  refine ⟨rfl, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _,
    Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.le_add_right _ _⟩

private lemma unpack2_div {S u v : ℕ} (hv : v < S) : pack2 S u v / S = u :=
  div_pack_eq hv

private lemma unpack2_mod {S u v : ℕ} (hv : v < S) : pack2 S u v % S = v :=
  mod_pack_eq hv

private lemma unpack4_div {S u v x y : ℕ} (hx : x < S) (hy : y < S) :
    pack4 S u v x y / bS2 S = pack2 S u v :=
  div_pack_eq (pack2_lt hx hy)

private lemma unpack4_mod {S u v x y : ℕ} (hx : x < S) (hy : y < S) :
    pack4 S u v x y % bS2 S = pack2 S x y :=
  mod_pack_eq (pack2_lt hx hy)

private lemma unpack5_div {S u w v x y : ℕ} (hy : y < S) :
    pack5 S u w v x y / S = pack4 S u w v x :=
  div_pack_eq hy

private lemma unpack5_mod {S u w v x y : ℕ} (hy : y < S) :
    pack5 S u w v x y % S = y :=
  mod_pack_eq hy

private lemma unpack6_div {S u v a b x y : ℕ} (hx : x < S) (hy : y < S) :
    pack6 S u v a b x y / bS2 S = pack4 S u v a b :=
  div_pack_eq (pack2_lt hx hy)

private lemma unpack6_mod {S u v a b x y : ℕ} (hx : x < S) (hy : y < S) :
    pack6 S u v a b x y % bS2 S = pack2 S x y :=
  mod_pack_eq (pack2_lt hx hy)

private lemma pack2_eq_iff {S : ℕ} {u₁ v₁ u₂ v₂ : Fin S} :
    pack2 S u₁.val v₁.val = pack2 S u₂.val v₂.val ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  simpa [pack2, Fin.ext_iff, finProdFinEquiv, Nat.add_comm] using
    finProdFinEquiv.apply_eq_iff_eq (x := (u₁, v₁)) (y := (u₂, v₂))

theorem balancedGateEquivFin_bounds (S R : ℕ) (g : BalancedGate (Fin S) R) :
    match g with
    | .leafTrue => (balancedGateEquivFin S R g).val = 0
    | .andTrue => (balancedGateEquivFin S R g).val = 1
    | .orP _ _ _ =>
        bOffOrP ≤ (balancedGateEquivFin S R g).val ∧
          (balancedGateEquivFin S R g).val < bOffOrQ S R
    | .orQ _ _ _ _ _ =>
        bOffOrQ S R ≤ (balancedGateEquivFin S R g).val ∧
          (balancedGateEquivFin S R g).val < bOffAndPPlug S R
    | .andPPlug _ _ _ _ _ =>
        bOffAndPPlug S R ≤ (balancedGateEquivFin S R g).val ∧
          (balancedGateEquivFin S R g).val < bOffAndQComp S R
    | .andQComp _ _ _ _ _ _ _ =>
        bOffAndQComp S R ≤ (balancedGateEquivFin S R g).val ∧
          (balancedGateEquivFin S R g).val < bOffAndQLeft S R
    | .andQLeft _ _ _ _ _ _ =>
        bOffAndQLeft S R ≤ (balancedGateEquivFin S R g).val ∧
          (balancedGateEquivFin S R g).val < bOffAndQRight S R
    | .andQRight _ _ _ _ _ _ =>
        bOffAndQRight S R ≤ (balancedGateEquivFin S R g).val ∧
          (balancedGateEquivFin S R g).val < bOffAndAccept S R
    | .andAccept _ =>
        bOffAndAccept S R ≤ (balancedGateEquivFin S R g).val ∧
          (balancedGateEquivFin S R g).val < bOffOutput S R
    | .output => (balancedGateEquivFin S R g).val = bOffOutput S R := by
  cases g with
  | leafTrue | andTrue | output => exact balancedGateEquivFin_val S R _
  | orP r u v =>
    have h := Nat.mul_add_lt_mul_of_lt_of_lt r.isLt (pack2_lt u.isLt v.isLt)
    rw [balancedGateEquivFin_val]; dsimp only; unfold encOrP bOffOrQ bOffOrP; omega
  | orQ r u v x y =>
    have h := Nat.mul_add_lt_mul_of_lt_of_lt r.isLt (pack4_lt u.isLt v.isLt x.isLt y.isLt)
    rw [balancedGateEquivFin_val]; dsimp only; unfold encOrQ bOffAndPPlug; omega
  | andPPlug r u v x y =>
    have h := Nat.mul_add_lt_mul_of_lt_of_lt r.isLt (pack4_lt u.isLt v.isLt x.isLt y.isLt)
    rw [balancedGateEquivFin_val]; dsimp only; unfold bOffAndQComp; omega
  | andQComp r u v a b x y =>
    have h := Nat.mul_add_lt_mul_of_lt_of_lt r.isLt
      (pack6_lt u.isLt v.isLt a.isLt b.isLt x.isLt y.isLt)
    rw [balancedGateEquivFin_val]; dsimp only; unfold bOffAndQLeft; omega
  | andQLeft r u w v x y =>
    have h := Nat.mul_add_lt_mul_of_lt_of_lt r.isLt (pack5_lt u.isLt w.isLt v.isLt x.isLt y.isLt)
    rw [balancedGateEquivFin_val]; dsimp only; unfold bOffAndQRight; omega
  | andQRight r u w v x y =>
    have h := Nat.mul_add_lt_mul_of_lt_of_lt r.isLt (pack5_lt u.isLt w.isLt v.isLt x.isLt y.isLt)
    rw [balancedGateEquivFin_val]; dsimp only; unfold bOffAndAccept; omega
  | andAccept v =>
    have h := v.isLt
    rw [balancedGateEquivFin_val]; dsimp only; unfold bOffOutput; omega

/-- `gateLayer S R g.val` equals the layer of `g` in `balancedCircuitFin`. -/
theorem gateLayer_eq {S : ℕ} {start : Fin S} {accept : Fin S → Prop}
    {stay : Fin S → Fin S → Prop} {pushPop : Fin S → Fin S → Fin S → Fin S → Prop} {R : ℕ}
    (g : Fin (balancedGateCount S R)) :
    gateLayer S R g.val = (balancedCircuitFin start accept stay pushPop R).layer g := by
  rw [← (balancedGateEquivFin S R).apply_symm_apply g]
  generalize (balancedGateEquivFin S R).symm g = bg
  simp only [balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex_layer, balancedCircuit]
  have hm := off_mono S R
  have hbg := balancedGateEquivFin_bounds S R bg
  have hval := balancedGateEquivFin_val S R bg
  generalize (balancedGateEquivFin S R bg).val = idx at hbg hval ⊢
  unfold gateLayer
  cases bg with
  | leafTrue | andTrue =>
    dsimp only at hbg
    simp [BalancedGate.layer, hbg]
  | orP r u v =>
    dsimp only [encOrP] at hbg hval
    simp only [BalancedGate.layer]
    repeat rw [ite_eq_right (by omega)]
    rw [ite_eq_left (by omega), hval, block_sub_div (pack2_lt u.isLt v.isLt)]
  | orQ r u v x y | andPPlug r u v x y =>
    dsimp only [encOrQ] at hbg hval
    simp only [BalancedGate.layer]
    repeat rw [ite_eq_right (by omega)]
    rw [ite_eq_left (by omega), hval, block_sub_div (pack4_lt u.isLt v.isLt x.isLt y.isLt)]
  | andQComp r u v a b x y =>
    dsimp only at hbg hval
    simp only [BalancedGate.layer]
    repeat rw [ite_eq_right (by omega)]
    rw [ite_eq_left (by omega), hval,
      block_sub_div (pack6_lt u.isLt v.isLt a.isLt b.isLt x.isLt y.isLt)]
  | andQLeft r u w v x y | andQRight r u w v x y =>
    dsimp only at hbg hval
    simp only [BalancedGate.layer]
    repeat rw [ite_eq_right (by omega)]
    rw [ite_eq_left (by omega), hval,
      block_sub_div (pack5_lt u.isLt w.isLt v.isLt x.isLt y.isLt)]
  | andAccept _ =>
    dsimp only at hbg
    simp only [BalancedGate.layer]
    repeat rw [ite_eq_right (by omega)]
    rw [ite_eq_left hbg.2]
  | output =>
    dsimp only at hbg
    simp only [BalancedGate.layer]
    repeat rw [ite_eq_right (by omega)]

/-- Exact agreement of `gateKindTag`, `gateChild1`, and `gateChild2` with
`balancedCircuitFin.kind`. -/
theorem gateKind_eq {S : ℕ} {start : Fin S} {accept : Fin S → Prop}
    {stay : Fin S → Fin S → Prop} {pushPop : Fin S → Fin S → Fin S → Fin S → Prop} {R : ℕ}
    (g : Fin (balancedGateCount S R)) :
    match (balancedCircuitFin start accept stay pushPop R).kind g with
    | .leaf true => gateKindTag S R g.val = 0
    | .leaf false => False
    | .and (.unary c) =>
        gateKindTag S R g.val = 1 ∧ gateChild1 S R start.val g.val = c.val
    | .and (.binary l r) =>
        gateKindTag S R g.val = 2 ∧
        gateChild1 S R start.val g.val = l.val ∧
        gateChild2 S R g.val = r.val
    | .or => gateKindTag S R g.val = 3 := by
  rw [← (balancedGateEquivFin S R).apply_symm_apply g]
  generalize (balancedGateEquivFin S R).symm g = bg
  have hm := off_mono S R
  have hbg := balancedGateEquivFin_bounds S R bg
  have hval := balancedGateEquivFin_val S R bg
  have hkind : (balancedCircuitFin start accept stay pushPop R).kind (balancedGateEquivFin S R bg) =
      (BalancedGate.kind start bg).map (balancedGateEquivFin S R) := by
    simp [balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex, balancedCircuit]
  have htag2 (idx : ℕ) (hlo : bOffAndPPlug S R ≤ idx) (hhi : idx < bOffAndAccept S R) :
      gateKindTag S R idx = 2 := by
    unfold gateKindTag
    split_ifs <;> omega
  rw [hkind]
  generalize (balancedGateEquivFin S R bg).val = idx at hbg hval ⊢
  cases bg with
  | leafTrue =>
    dsimp only at hbg
    simp [BalancedGate.kind, GateKind.map, hbg, gateKindTag]
  | andTrue =>
    dsimp only at hbg
    simp [BalancedGate.kind, GateKind.map, AndInputs.map, balancedGateEquivFin_val, hbg,
      gateKindTag, gateChild1]
  | orP _ _ _ | orQ _ _ _ _ _ | output =>
    dsimp only at hbg
    simp only [BalancedGate.kind, GateKind.map, gateKindTag]
    split_ifs <;> omega
  | andPPlug r u v x y =>
    dsimp only at hbg hval
    have hp := pack4_lt u.isLt v.isLt x.isLt y.isLt
    simp only [BalancedGate.kind, GateKind.map, AndInputs.map, balancedGateEquivFin_val,
      Fin.val_castSucc, encOrQ, encOrP, gateChild1, gateChild2]
    refine ⟨htag2 idx hbg.1 (by omega), ?_, ?_⟩
    · repeat rw [ite_eq_right (by omega)]
      rw [ite_eq_left hbg, hval, block_sub_div hp, block_sub_mod hp]
    · rw [ite_eq_left hbg, hval, block_sub_div hp, block_sub_mod hp, unpack4_mod x.isLt y.isLt]
  | andQComp r u v a b x y =>
    dsimp only at hbg hval
    have hp := pack6_lt u.isLt v.isLt a.isLt b.isLt x.isLt y.isLt
    simp only [BalancedGate.kind, GateKind.map, AndInputs.map, balancedGateEquivFin_val,
      Fin.val_castSucc, encOrQ, gateChild1, gateChild2]
    refine ⟨htag2 idx (by omega) (by omega), ?_, ?_⟩
    · repeat rw [ite_eq_right (by omega)]
      rw [ite_eq_left hbg, hval, block_sub_div hp, block_sub_mod hp, unpack6_div x.isLt y.isLt]
    · repeat rw [ite_eq_right (by omega)]
      rw [ite_eq_left hbg, hval, block_sub_div hp, block_sub_mod hp, unpack6_div x.isLt y.isLt,
        unpack6_mod x.isLt y.isLt, unpack4_mod a.isLt b.isLt]
      rfl
  | andQLeft r u w v x y =>
    dsimp only at hbg hval
    have hp := pack5_lt u.isLt w.isLt v.isLt x.isLt y.isLt
    simp only [BalancedGate.kind, GateKind.map, AndInputs.map, balancedGateEquivFin_val,
      Fin.val_castSucc, encOrP, encOrQ, gateChild1, gateChild2]
    refine ⟨htag2 idx (by omega) (by omega), ?_, ?_⟩
    · repeat rw [ite_eq_right (by omega)]
      rw [ite_eq_left hbg, hval, block_sub_div hp, block_sub_mod hp, unpack5_div y.isLt,
        unpack4_div v.isLt x.isLt]
    · repeat rw [ite_eq_right (by omega)]
      rw [ite_eq_left hbg, hval, block_sub_div hp, block_sub_mod hp, unpack5_div y.isLt,
        unpack5_mod y.isLt, unpack4_div v.isLt x.isLt, unpack4_mod v.isLt x.isLt,
        unpack2_mod w.isLt, unpack2_div x.isLt, unpack2_mod x.isLt]
      rfl
  | andQRight r u w v x y =>
    dsimp only at hbg hval
    have hp := pack5_lt u.isLt w.isLt v.isLt x.isLt y.isLt
    simp only [BalancedGate.kind, GateKind.map, AndInputs.map, balancedGateEquivFin_val,
      Fin.val_castSucc, encOrP, encOrQ, gateChild1, gateChild2]
    refine ⟨htag2 idx (by omega) hbg.2, ?_, ?_⟩
    · repeat rw [ite_eq_right (by omega)]
      rw [ite_eq_left hbg, hval, block_sub_div hp, block_sub_mod hp, unpack5_div y.isLt,
        unpack5_mod y.isLt, unpack4_div v.isLt x.isLt, unpack4_mod v.isLt x.isLt,
        unpack2_mod x.isLt]
      rfl
    · repeat rw [ite_eq_right (by omega)]
      rw [ite_eq_left hbg, hval, block_sub_div hp, block_sub_mod hp, unpack5_div y.isLt,
        unpack4_div v.isLt x.isLt, unpack4_mod v.isLt x.isLt, unpack2_mod w.isLt,
        unpack2_div x.isLt]
      rfl
  | andAccept v =>
    dsimp only at hbg hval
    simp only [BalancedGate.kind, GateKind.map, AndInputs.map, balancedGateEquivFin_val,
      Fin.val_last, gateChild1]
    refine ⟨by unfold gateKindTag; split_ifs <;> omega, ?_⟩
    repeat rw [ite_eq_right (by omega)]
    rw [ite_eq_left hbg, hval, Nat.add_sub_cancel_left]

/-- Every output of `gateChild2` is strictly below `balancedGateCount S R`. -/
theorem gateChild2_lt_balancedGateCount (S R g : ℕ) :
    gateChild2 S R g < balancedGateCount S R := by
  have hm := off_mono S R
  by_cases hbin : bOffAndPPlug S R ≤ g ∧ g < bOffAndAccept S R
  · have hSpos : 0 < S := by
      by_contra h0
      have hS : S = 0 := by omega
      subst hS
      simp [bOffAndPPlug, bOffAndQComp, bOffAndQLeft, bOffAndQRight, bOffAndAccept,
        bS4, bS5, bS6, bS2] at hbin
      omega
    have hgLt : g < balancedGateCount S R := by
      rw [balancedGateCount_eq_bOffOutput_succ]
      omega
    have htag2 : gateKindTag S R g = 2 := by
      unfold gateKindTag
      split_ifs <;> omega
    have hgk := gateKind_eq (start := (⟨0, hSpos⟩ : Fin S)) (accept := fun _ => False)
      (stay := fun _ _ => False) (pushPop := fun _ _ _ _ => False) ⟨g, hgLt⟩
    cases hk : (balancedCircuitFin (⟨0, hSpos⟩ : Fin S) (fun _ => False) (fun _ _ => False)
        (fun _ _ _ _ => False) R).kind ⟨g, hgLt⟩ with
    | and inp =>
      cases inp with
      | binary _ r =>
        simp only [hk] at hgk
        exact hgk.2.2 ▸ r.isLt
      | unary _ =>
        simp only [hk] at hgk
        omega
    | leaf b =>
      cases b <;> simp only [hk] at hgk
      omega
    | or =>
      simp only [hk] at hgk
      omega
  · have h0 : gateChild2 S R g = 0 := by
      unfold gateChild2
      repeat rw [ite_eq_right (by omega)]
    rw [h0, balancedGateCount_eq_bOffOutput_succ]
    omega

/-- Exact agreement of `orChildBool` (fed with bits queried at `orChildQuery1` and `orChildQuery2`)
with `orChild` of the `AuxPDA` balanced circuit `balancedCircuitFin`. -/
theorem orChildBool_eq {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State']
    (M' : AuxPDA k Bool StackSym State') (w : List Bool) (s R : ℕ)
    (g c : Fin (balancedGateCount
      (surfBound k (Fintype.card State') (Fintype.card StackSym) w.length s) R)) :
    let S := surfBound k (Fintype.card State') (Fintype.card StackSym) w.length s
    let C := balancedCircuitFin
      (⟨startSurfID M' w.length s, startSurfID_lt M' w.length s⟩ : Fin S)
      (fun v => acceptSurfBool (k := k) (StackSym := StackSym) (State' := State')
        w.length s v.val = true)
      (fun a b => staySurfBool M' w.length s a.val b.val
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
          w.length s a.val) false) = true)
      (fun a a' b' b => pushPopSurfBool M' w.length s a.val a'.val b'.val b.val
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
          w.length s a.val) false)
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
          w.length s b'.val) false) = true)
      R
    let b1 := w.getD (orChildQuery1 (k := k) (StackSym := StackSym) (State' := State')
      S R w.length s g.val) false
    let b2 := w.getD (orChildQuery2 (k := k) (StackSym := StackSym) (State' := State')
      S R w.length s g.val) false
    orChildBool M' S R w.length s g.val c.val b1 b2 = true ↔ C.orChild g c := by
  intro S C b1 b2
  dsimp only [b1, b2]
  rw [← (balancedGateEquivFin S R).apply_symm_apply g,
    ← (balancedGateEquivFin S R).apply_symm_apply c]
  generalize (balancedGateEquivFin S R).symm g = bg
  generalize (balancedGateEquivFin S R).symm c = bc
  simp only [C, balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex, balancedCircuit,
    Equiv.symm_apply_apply]
  have hm := off_mono S R
  have hbg := balancedGateEquivFin_bounds S R bg
  have hbc := balancedGateEquivFin_bounds S R bc
  have hgv := balancedGateEquivFin_val S R bg
  have hcv := balancedGateEquivFin_val S R bc
  generalize (balancedGateEquivFin S R bg).val = vg at hbg hgv ⊢
  generalize (balancedGateEquivFin S R bc).val = vc at hbc hcv ⊢
  have hvc1 : vc = 1 ↔ bc = .andTrue := by
    cases bc <;> dsimp only at hbc <;> simp [hbc] <;> omega
  unfold orChildBool
  cases bg with
  | orP r u v =>
    dsimp only [encOrP] at hbg hgv
    have hp := pack2_lt u.isLt v.isLt
    simp only [orChildQuery1, hbg, and_self, ↓reduceIte]
    rw [hgv, block_sub_div hp, block_sub_mod hp, unpack2_div v.isLt, unpack2_mod v.isLt]
    rcases r with ⟨r | r, hr⟩
    · simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hvc1]
      cases bc <;> simp [BalancedGate.orChild, Fin.ext_iff]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      cases bc with
      | andPPlug r' u' v' x' y' =>
        dsimp only at hbc hcv
        have hpc := pack4_lt u'.isLt v'.isLt x'.isLt y'.isLt
        simp only [hbc, and_self, true_and, BalancedGate.orChild]
        rw [hcv, block_sub_div hpc, block_sub_mod hpc, unpack4_div x'.isLt y'.isLt]
        simp only [Nat.add_right_cancel_iff, pack2_eq_iff]
      | _ =>
        dsimp only at hbc
        simp only [BalancedGate.orChild, iff_false, not_and]
        omega
  | orQ r u v x y =>
    dsimp only [encOrQ] at hbg hgv
    have hp := pack4_lt u.isLt v.isLt x.isLt y.isLt
    simp only [orChildQuery1, orChildQuery2, show ¬(bOffOrP ≤ vg ∧ vg < bOffOrQ S R) by omega,
      hbg, and_self, ↓reduceIte]
    rw [hgv, block_sub_div hp, block_sub_mod hp, unpack4_div x.isLt y.isLt,
      unpack4_mod x.isLt y.isLt, unpack2_div v.isLt, unpack2_mod v.isLt,
      unpack2_div y.isLt, unpack2_mod y.isLt]
    rcases r with ⟨r | r, hr⟩
    · simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hvc1]
      cases bc <;> simp [BalancedGate.orChild, Fin.ext_iff]
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      cases bc with
      | andQComp r' u' v' a' b' x' y' =>
        dsimp only at hbc hcv
        have hpc := pack6_lt u'.isLt v'.isLt a'.isLt b'.isLt x'.isLt y'.isLt
        rw [ite_eq_left hbc, hcv, block_sub_div hpc, block_sub_mod hpc,
          unpack6_div x'.isLt y'.isLt, unpack6_mod x'.isLt y'.isLt, unpack4_div a'.isLt b'.isLt]
        simp only [decide_eq_true_eq, BalancedGate.orChild, Nat.add_right_cancel_iff,
          pack2_eq_iff, and_assoc]
      | andQLeft r' u' w' v' x' y' | andQRight r' u' w' v' x' y' =>
        dsimp only at hbc hcv
        have hpc := pack5_lt u'.isLt w'.isLt v'.isLt x'.isLt y'.isLt
        repeat rw [ite_eq_right (by omega)]
        rw [ite_eq_left hbc, hcv, block_sub_div hpc, block_sub_mod hpc,
          unpack5_div y'.isLt, unpack5_mod y'.isLt, unpack4_div v'.isLt x'.isLt,
          unpack4_mod v'.isLt x'.isLt, unpack2_div w'.isLt, unpack2_div x'.isLt,
          unpack2_mod x'.isLt]
        simp only [decide_eq_true_eq, BalancedGate.orChild, Nat.add_right_cancel_iff, Fin.ext_iff]
      | _ =>
        dsimp only at hbc
        repeat rw [ite_eq_right (by omega)]
        simp [BalancedGate.orChild]
  | output =>
    dsimp only at hbg
    repeat rw [ite_eq_right (by omega)]
    rw [ite_eq_left hbg]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    cases bc with
    | andAccept v =>
      dsimp only at hbc hcv
      simp only [hbc, and_self, true_and, BalancedGate.orChild]
      rw [hcv, Nat.add_sub_cancel_left]
    | _ =>
      dsimp only at hbc
      simp only [BalancedGate.orChild, iff_false, not_and]
      omega
  | _ =>
    dsimp only at hbg
    repeat rw [ite_eq_right (by omega)]
    simp [BalancedGate.orChild]

/-- Layer `1` of `balancedCircuitFin` consists exclusively of gate `1` (`andTrue`). -/
theorem layer_eq_one_iff {S : ℕ} {start : Fin S} {accept : Fin S → Prop}
    {stay : Fin S → Fin S → Prop} {pushPop : Fin S → Fin S → Fin S → Fin S → Prop} {R : ℕ}
    (u : Fin (balancedGateCount S R)) :
    (balancedCircuitFin start accept stay pushPop R).layer u = 1 ↔
      u = balancedGateEquivFin S R .andTrue := by
  rw [← (balancedGateEquivFin S R).apply_symm_apply u]
  generalize (balancedGateEquivFin S R).symm u = bg
  simp only [balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex_layer, balancedCircuit,
    Equiv.apply_eq_iff_eq]
  cases bg with
  | andTrue => simp [BalancedGate.layer]
  | _ => simp [BalancedGate.layer]

/-- Layer `2 * R + 4` of `balancedCircuitFin` consists exclusively of `balancedOutputGate S R`. -/
theorem layer_eq_top_iff {S : ℕ} {start : Fin S} {accept : Fin S → Prop}
    {stay : Fin S → Fin S → Prop} {pushPop : Fin S → Fin S → Fin S → Fin S → Prop} {R : ℕ}
    (g : Fin (balancedGateCount S R)) :
    (balancedCircuitFin start accept stay pushPop R).layer g = 2 * R + 4 ↔
      g = balancedOutputGate S R := by
  rw [← (balancedGateEquivFin S R).apply_symm_apply g]
  generalize (balancedGateEquivFin S R).symm g = bg
  simp only [balancedCircuitFin, balancedOutputGate, LayeredSemiUnboundedCircuit.reindex_layer,
    balancedCircuit, Equiv.apply_eq_iff_eq]
  cases bg with
  | output => simp [BalancedGate.layer]
  | leafTrue | andTrue | andAccept _ => simp [BalancedGate.layer]
  | orP r _ _ | orQ r _ _ _ _ | andPPlug r _ _ _ _ | andQComp r _ _ _ _ _ _
  | andQLeft r _ _ _ _ _ | andQRight r _ _ _ _ _ =>
    have := r.isLt
    simp only [BalancedGate.layer, reduceCtorEq, iff_false]
    omega

/-- Every gate in `balancedCircuitFin` has layer at most `2 * R + 4`. -/
theorem balancedCircuitFin_layer_le {S : ℕ} {start : Fin S} {accept : Fin S → Prop}
    {stay : Fin S → Fin S → Prop} {pushPop : Fin S → Fin S → Fin S → Fin S → Prop} {R : ℕ}
    (g : Fin (balancedGateCount S R)) :
    (balancedCircuitFin start accept stay pushPop R).layer g ≤ 2 * R + 4 := by
  rw [← (balancedGateEquivFin S R).apply_symm_apply g]
  generalize (balancedGateEquivFin S R).symm g = bg
  simp only [balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex_layer, balancedCircuit]
  cases bg with
  | leafTrue | andTrue | andAccept _ | output => simp [BalancedGate.layer]
  | orP r _ _ | orQ r _ _ _ _ | andPPlug r _ _ _ _ | andQComp r _ _ _ _ _ _
  | andQLeft r _ _ _ _ _ | andQRight r _ _ _ _ _ =>
    have := r.isLt; simp only [BalancedGate.layer]; omega

/-- At layer `0` (`m = 0`), the exact layer summary of `balancedCircuitFin` is `⟨1, w 1⟩` whenever
leaves have weight `0`. -/
theorem balancedCircuitFin_layerSummary_zero {S : ℕ} {start : Fin S} {accept : Fin S → Prop}
    {stay : Fin S → Fin S → Prop} {pushPop : Fin S → Fin S → Fin S → Fin S → Prop} {R : ℕ}
    (w : Fin (balancedGateCount S R) → ℕ)
    (hleaf : ∀ x b, (balancedCircuitFin start accept stay pushPop R).kind x = .leaf b → w x = 0) :
    (balancedCircuitFin start accept stay pushPop R).layerSummary w 0 =
      ⟨1, w (balancedGateEquivFin S R .andTrue)⟩ := by
  let C := balancedCircuitFin start accept stay pushPop R
  rw [C.layerSummary_zero_of_leaf_zero w (balancedCircuitFin_inNormalForm _ _ _ _ _) hleaf]
  have heval1 : C.Eval (balancedGateEquivFin S R .andTrue) := by
    rw [C.eval_andUnary (c := balancedGateEquivFin S R .leafTrue)
      (by simp [C, balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex, balancedCircuit,
        BalancedGate.kind, GateKind.map, AndInputs.map]),
      C.eval_leaf (b := true)
      (by simp [C, balancedCircuitFin, LayeredSemiUnboundedCircuit.reindex, balancedCircuit,
        BalancedGate.kind, GateKind.map])]
  have hset : C.trueAndGatesAt 0 = {balancedGateEquivFin S R .andTrue} := by
    ext u
    simp only [LayeredSemiUnboundedCircuit.trueAndGatesAt, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton, Nat.mul_zero, zero_add]
    exact ⟨fun h => (layer_eq_one_iff u).mp h.1,
      fun h => h ▸ ⟨(layer_eq_one_iff _).mpr rfl, heval1⟩⟩
  simp [hset]

end Agreement

/-! ### Native `ComputableInSpaceWithOutput` certificates -/

section InSpace

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

@[local fun_prop]
private theorem bS2_inSpace {S : α → ℕ} (hS : ComputableInSpaceWithOutput S encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => bS2 (S x)) encIn encNat Bs := by
  space [bS2]

@[local fun_prop]
private theorem bS4_inSpace {S : α → ℕ} (hS : ComputableInSpaceWithOutput S encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => bS4 (S x)) encIn encNat Bs := by
  space [bS4]

@[local fun_prop]
private theorem bS5_inSpace {S : α → ℕ} (hS : ComputableInSpaceWithOutput S encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => bS5 (S x)) encIn encNat Bs := by
  space [bS5]

@[local fun_prop]
private theorem bS6_inSpace {S : α → ℕ} (hS : ComputableInSpaceWithOutput S encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => bS6 (S x)) encIn encNat Bs := by
  space [bS6]

@[local fun_prop]
theorem bOffOrQ_inSpace {S R : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
      (hR : ComputableInSpaceWithOutput R encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => bOffOrQ (S x) (R x)) encIn encNat Bs := by
  space [bOffOrQ]

@[local fun_prop]
theorem bOffAndPPlug_inSpace {S R : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
      (hR : ComputableInSpaceWithOutput R encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => bOffAndPPlug (S x) (R x)) encIn encNat Bs := by
  space [bOffAndPPlug]

@[local fun_prop]
theorem bOffAndQComp_inSpace {S R : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
      (hR : ComputableInSpaceWithOutput R encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => bOffAndQComp (S x) (R x)) encIn encNat Bs := by
  space [bOffAndQComp]

@[local fun_prop]
theorem bOffAndQLeft_inSpace {S R : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
      (hR : ComputableInSpaceWithOutput R encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => bOffAndQLeft (S x) (R x)) encIn encNat Bs := by
  space [bOffAndQLeft]

@[local fun_prop]
theorem bOffAndQRight_inSpace {S R : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
      (hR : ComputableInSpaceWithOutput R encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => bOffAndQRight (S x) (R x)) encIn encNat Bs := by
  space [bOffAndQRight]

@[local fun_prop]
theorem bOffAndAccept_inSpace {S R : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
      (hR : ComputableInSpaceWithOutput R encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => bOffAndAccept (S x) (R x)) encIn encNat Bs := by
  space [bOffAndAccept]

@[local fun_prop]
theorem bOffOutput_inSpace {S R : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
      (hR : ComputableInSpaceWithOutput R encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => bOffOutput (S x) (R x)) encIn encNat Bs := by
  space [bOffOutput]

theorem balancedGateCount_inSpace {S R : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
      (hR : ComputableInSpaceWithOutput R encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => balancedGateCount (S x) (R x)) encIn encNat Bs :=
  (budget_natSucc (bOffOutput_inSpace hS hR)).of_enc_eq fun _ => rfl

theorem gateLayer_inSpace {S R g : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hR : ComputableInSpaceWithOutput R encIn encNat Bs)
    (hg : ComputableInSpaceWithOutput g encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => gateLayer (S x) (R x) (g x)) encIn encNat Bs := by
  space [gateLayer, bOffOrP]

theorem gateKindTag_inSpace {S R g : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hR : ComputableInSpaceWithOutput R encIn encNat Bs)
    (hg : ComputableInSpaceWithOutput g encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => gateKindTag (S x) (R x) (g x)) encIn encNat Bs := by
  space [gateKindTag]

theorem gateChild1_inSpace {S R st g : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hR : ComputableInSpaceWithOutput R encIn encNat Bs)
    (hst : ComputableInSpaceWithOutput st encIn encNat Bs)
    (hg : ComputableInSpaceWithOutput g encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => gateChild1 (S x) (R x) (st x) (g x)) encIn encNat Bs := by
  space [gateChild1, encOrP, bOffOrP, pack2]

theorem gateChild2_inSpace {S R g : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hR : ComputableInSpaceWithOutput R encIn encNat Bs)
    (hg : ComputableInSpaceWithOutput g encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x => gateChild2 (S x) (R x) (g x)) encIn encNat Bs := by
  space [gateChild2, bOffOrP]

attribute [local fun_prop] surfQueryIdx_inSpace acceptSurfBool_inSpace

theorem orChildQuery1_inSpace {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State'] (cSpace : ℕ) {S R n g : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hR : ComputableInSpaceWithOutput R encIn encNat Bs)
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hg : ComputableInSpaceWithOutput g encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x =>
      orChildQuery1 (k := k) (StackSym := StackSym) (State' := State')
        (S x) (R x) (n x) (cSpace * (Nat.log2 (n x) + 1)) (g x)) encIn encNat Bs := by
  space [orChildQuery1, bOffOrP]

theorem orChildQuery2_inSpace {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State'] (cSpace : ℕ) {S R n g : α → ℕ}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hR : ComputableInSpaceWithOutput R encIn encNat Bs)
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hg : ComputableInSpaceWithOutput g encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun x =>
      orChildQuery2 (k := k) (StackSym := StackSym) (State' := State')
        (S x) (R x) (n x) (cSpace * (Nat.log2 (n x) + 1)) (g x)) encIn encNat Bs := by
  space [orChildQuery2]

@[local fun_prop]
private theorem staySurfBool_dyn_inSpace {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State']
    (M' : AuxPDA k Bool StackSym State') (cSpace : ℕ) {n u v : α → ℕ} {b1 : α → Bool}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hu : ComputableInSpaceWithOutput u encIn encNat Bs)
    (hv : ComputableInSpaceWithOutput v encIn encNat Bs)
    (hb1 : ComputableInSpaceWithOutput b1 encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun x =>
      staySurfBool M' (n x) (cSpace * (Nat.log2 (n x) + 1)) (u x) (v x) (b1 x))
      encIn encBool Bs :=
  (budget_ite hb1
    (staySurfBool_inSpace M' cSpace true hn hu hv)
    (staySurfBool_inSpace M' cSpace false hn hu hv)).of_enc_eq fun x => by
      cases b1 x <;> rfl

@[local fun_prop]
private theorem pushPopSurfBool_dyn_inSpace {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State']
    (M' : AuxPDA k Bool StackSym State') (cSpace : ℕ) {n u x' y v : α → ℕ} {b1 b2 : α → Bool}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hu : ComputableInSpaceWithOutput u encIn encNat Bs)
    (hx : ComputableInSpaceWithOutput x' encIn encNat Bs)
    (hy : ComputableInSpaceWithOutput y encIn encNat Bs)
    (hv : ComputableInSpaceWithOutput v encIn encNat Bs)
    (hb1 : ComputableInSpaceWithOutput b1 encIn encBool Bs)
    (hb2 : ComputableInSpaceWithOutput b2 encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun a =>
      pushPopSurfBool M' (n a) (cSpace * (Nat.log2 (n a) + 1))
        (u a) (x' a) (y a) (v a) (b1 a) (b2 a))
      encIn encBool Bs :=
  (budget_ite hb1
    (budget_ite hb2
      (pushPopSurfBool_inSpace M' cSpace true true hn hu hx hy hv)
      (pushPopSurfBool_inSpace M' cSpace true false hn hu hx hy hv))
    (budget_ite hb2
      (pushPopSurfBool_inSpace M' cSpace false true hn hu hx hy hv)
      (pushPopSurfBool_inSpace M' cSpace false false hn hu hx hy hv))).of_enc_eq fun a => by
        cases b1 a <;> cases b2 a <;> rfl

theorem orChildBool_inSpace {k : ℕ} {StackSym State' : Type}
    [Fintype StackSym] [Fintype State']
    (M' : AuxPDA k Bool StackSym State') (cSpace : ℕ) {S R n g c : α → ℕ} {b1 b2 : α → Bool}
    (hS : ComputableInSpaceWithOutput S encIn encNat Bs)
    (hR : ComputableInSpaceWithOutput R encIn encNat Bs)
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hg : ComputableInSpaceWithOutput g encIn encNat Bs)
    (hc : ComputableInSpaceWithOutput c encIn encNat Bs)
    (hb1 : ComputableInSpaceWithOutput b1 encIn encBool Bs)
    (hb2 : ComputableInSpaceWithOutput b2 encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun x =>
      orChildBool M' (S x) (R x) (n x) (cSpace * (Nat.log2 (n x) + 1))
        (g x) (c x) (b1 x) (b2 x))
      encIn encBool Bs := by
  space [orChildBool, bOffOrP]

end InSpace

end Cslib.Complexity.LogCFL.BalancedEncoding
