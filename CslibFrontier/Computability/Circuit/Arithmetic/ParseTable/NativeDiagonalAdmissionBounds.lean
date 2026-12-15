/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalPublicAdmission
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyDecisionCost
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Sup
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLocalPublicAdmission
import all CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeButterflyStartup
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkRoomGrowth
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeVisitRegisterScale
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePayloadLevel
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectedSlots
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshGraphAdmission
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshAdmissionLoop
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshDecoder
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshTableAdmission
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRegionAdmission
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShape
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshPayload
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTableHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshPortTables
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShapeHandoff
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalArena
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLoop

/-!
# Linear-in-volume word and clock bounds for shifted `AdmissionAndDirectory`

Whereas `DecisionRoot.bound_polynomial` establishes an existential polynomial exponent in
`physicalScale`, the border verifier uses a fixed word width `V = ⌈20 * log₂(n * R)⌉`. This
module separates the volume scale `B = workBase + h * 2 ^ h * (stageBits + growthBits + 1)`
from the small scale `S = h + depth + width + outputBases + 2`. It uses
`PolyBounded S f` for quantities polynomial in `S`. The predicate
`LinBig B S f` allows one additional factor `B + 1`. Every register and capacity word in
`shiftedBound` is **linear** in `B` up to a polynomial in `S`.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM
open Cslib.Circuits.Frontier.ShrinkPacking Cslib.Circuits.Frontier.ShrinkPacking.Geometry
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable
open Cslib.Circuits.Frontier.PortRefresh.BundlePlan
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
open Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ButterflyRoot
open RecordWords
open Turing.MultiTapeTM

/-! ### Part 1: Polynomial bounds in `S` and linear bounds in `B` -/

/-- A function bounded by the size itself is polynomially bounded. -/
private theorem _root_.Turing.MultiTapeTM.PolyBounded.of_le {α : Type} {S f : α → ℕ}
    (h : ∀ x, f x ≤ S x) : PolyBounded S f :=
  PolyBounded.self.mono h

private def LinBig {α : Type} (B S : α → ℕ) (f : α → ℕ) : Prop :=
  ∃ C e : ℕ, ∀ x, f x ≤ C * (B x + 1) * (S x + 1) ^ e

private structure LinDim {α : Type} (B S : α → ℕ) (f : α → ℕ) : Prop where
  val : PolyBounded S f
  span : LinBig B S (fun x => 2 ^ f x)

private def LinCols {α ι : Type} (B S : α → ℕ) (f : α → ι → ℕ) : Prop :=
  ∀ i, LinBig B S (fun x => f x i)

private theorem LinBig.of_small {α : Type} {B S f : α → ℕ} (hf : PolyBounded S f) :
    LinBig B S f := by
  obtain ⟨C, e, hC⟩ := hf.exists_le
  refine ⟨C, e, fun x => (hC x).trans ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

private theorem LinBig.literal {α : Type} {B S : α → ℕ} (v : ℕ) : LinBig B S (fun _ => v) :=
  LinBig.of_small (.const v)

private theorem LinBig.of_le {α : Type} {B S f g : α → ℕ}
    (hg : LinBig B S g) (h : ∀ x, f x ≤ g x) : LinBig B S f := by
  obtain ⟨C, e, hC⟩ := hg
  exact ⟨C, e, fun x => (h x).trans (hC x)⟩

private theorem LinBig.input {α : Type} {B S f : α → ℕ} (h : ∀ x, f x ≤ B x) : LinBig B S f :=
  ⟨1, 0, fun x => by simpa using (h x).trans (Nat.le_succ _)⟩

private theorem LinBig.add {α : Type} {B S f g : α → ℕ}
    (hf : LinBig B S f) (hg : LinBig B S g) : LinBig B S (fun x => f x + g x) := by
  obtain ⟨C₁, e₁, h₁⟩ := hf
  obtain ⟨C₂, e₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, max e₁ e₂, fun x => ?_⟩
  rw [Nat.add_mul, Nat.add_mul]
  exact (Nat.add_le_add (h₁ x) (h₂ x)).trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left ..)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right ..))))

private theorem LinBig.mul_small_left {α : Type} {B S f g : α → ℕ}
    (hf : PolyBounded S f) (hg : LinBig B S g) : LinBig B S (fun x => f x * g x) := by
  obtain ⟨C₁, e₁, h₁⟩ := hf.exists_le
  obtain ⟨C₂, e₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, e₁ + e₂, fun x => ?_⟩
  calc f x * g x
      ≤ (C₁ * (S x + 1) ^ e₁) * (C₂ * (B x + 1) * (S x + 1) ^ e₂) := Nat.mul_le_mul (h₁ x) (h₂ x)
    _ = (C₁ * C₂) * (B x + 1) * (S x + 1) ^ (e₁ + e₂) := by rw [pow_add]; ring

private theorem LinBig.mul_small_right {α : Type} {B S f g : α → ℕ}
    (hf : LinBig B S f) (hg : PolyBounded S g) : LinBig B S (fun x => f x * g x) := by
  simpa only [Nat.mul_comm] using LinBig.mul_small_left hg hf

/-- Addresses for the second dart table are built from the same three linear quantities. -/
private theorem LinBig.dartBase {α : Type} {B S base positions arcs : α → ℕ}
    (hb : LinBig B S base) (hp : LinBig B S positions) (ha : LinBig B S arcs) :
    LinBig B S (fun x => NativeChildDartTable.dartBase (base x) (positions x) (arcs x)) := by
  have h := LinBig.mul_small_left (PolyBounded.const 2) ha
  exact (((((hb.add h).add hp).add h).add (.literal 1)).add h).add ha

private theorem LinBig.max {α : Type} {B S f g : α → ℕ}
    (hf : LinBig B S f) (hg : LinBig B S g) : LinBig B S (fun x => max (f x) (g x)) :=
  (hf.add hg).of_le fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

private theorem LinDim.literal {α : Type} {B S : α → ℕ} (v : ℕ) : LinDim B S (fun _ => v) :=
  ⟨.const v, LinBig.literal (2 ^ v)⟩

private theorem LinDim.add {α : Type} {B S f : α → ℕ} (v : ℕ) (hf : LinDim B S f) :
    LinDim B S (fun x => v + f x) :=
  ⟨(PolyBounded.const v).add hf.val, by
    simpa only [pow_add] using LinBig.mul_small_left (.const (2 ^ v)) hf.span⟩

private theorem LinDim.add_right {α : Type} {B S f : α → ℕ} (hf : LinDim B S f) (v : ℕ) :
    LinDim B S (fun x => f x + v) :=
  ⟨hf.val.add (.const v), by
    simpa only [pow_add] using LinBig.mul_small_right hf.span (.const (2 ^ v))⟩

private theorem LinCols.apply {α ι : Type} {B S : α → ℕ} {f : α → ι → ℕ}
    (i : ι) (h : LinCols B S f) : LinBig B S (fun x => f x i) := h i

private theorem LinCols.constant {α ι : Type} {B S : α → ℕ} (f : ι → ℕ) :
    LinCols B S (fun _ => f) := fun i => LinBig.literal (f i)

private theorem LinCols.cons {α : Type} {r : ℕ} {B S : α → ℕ} {f : α → ℕ} {g : α → Fin r → ℕ}
    (hf : LinBig B S f) (hg : LinCols B S g) :
    LinCols B S (fun x => Matrix.vecCons (f x) (g x)) :=
  Fin.cases hf fun i => hg i

private theorem LinCols.snoc {α : Type} {r : ℕ} {B S : α → ℕ} {f : α → Fin r → ℕ} {g : α → ℕ}
    (hf : LinCols B S f) (hg : LinBig B S g) :
    LinCols B S (fun x => Fin.snoc (f x) (g x)) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hg
  · simpa only [Fin.snoc_castSucc] using hf j

private theorem LinCols.append {α : Type} {a b : ℕ} {B S : α → ℕ}
    {f : α → Fin a → ℕ} {g : α → Fin b → ℕ} (hf : LinCols B S f) (hg : LinCols B S g) :
    LinCols B S (fun x => Fin.append (f x) (g x)) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using hf j
  · simpa only [Fin.append_right] using hg j

private theorem LinCols.update {α ι : Type} [DecidableEq ι] {B S : α → ℕ}
    {f : α → ι → ℕ} {g : α → ℕ} (i : ι) (hf : LinCols B S f) (hg : LinBig B S g) :
    LinCols B S (fun x => Function.update (f x) i (g x)) := by
  intro j
  by_cases h : j = i
  · subst h; simpa only [Function.update_self] using hg
  · simpa only [Function.update_of_ne h] using hf j

private theorem LinCols.largest {α ι : Type} [Fintype ι] {B S : α → ℕ} {f : α → ι → ℕ}
    (h : LinCols B S f) : LinBig B S (fun x => Capacity.largest (f x)) := by
  classical
  choose C e hCe using (show ∀ i, ∃ C e : ℕ, ∀ x, f x i ≤ C * (B x + 1) * (S x + 1) ^ e from h)
  refine ⟨Finset.univ.sup C, Finset.univ.sup e, fun x => ?_⟩
  refine Finset.sup_le fun i hi => (hCe i x).trans ?_
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Finset.le_sup (f := C) hi))
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Finset.le_sup (f := e) hi))

private structure LinGraph {α : Type} (B S : α → ℕ) (T : α → Tables) : Prop where
  colors : LinBig B S (fun x => (T x).colors)
  offsets : LinBig B S (fun x => (T x).offsets)
  targets : LinBig B S (fun x => (T x).targets)
  shifts : LinBig B S (fun x => (T x).shifts)

private structure LinCursor {α : Type} (B S : α → ℕ) (c : α → Cursor) : Prop where
  graph : LinGraph B S (fun x => (c x).graph)
  base : LinBig B S (fun x => (c x).base)
  widths : LinBig B S (fun x => (c x).widths)
  guesses : LinBig B S (fun x => (c x).guesses)
  widthBound : PolyBounded S (fun x => (c x).widthBound)

private structure LinArena {α : Type} (B S : α → ℕ) (a : α → Arena) : Prop where
  motifs : LinBig B S (fun x => (a x).motifs)
  desc : LinBig B S (fun x => (a x).desc)
  slots : LinBig B S (fun x => (a x).slots)
  count : LinBig B S (fun x => (a x).count)
  ranks : LinBig B S (fun x => (a x).rankBase)
  widths : LinBig B S (fun x => (a x).widths)
  routes : LinBig B S (fun x => (a x).routes)

-- Restrict search to the polynomial operations used in the layout formulas.
local syntax "small_arith" : tactic
local syntax "lin_arith" : tactic

macro_rules
  | `(tactic| small_arith) => `(tactic|
  first
  | with_reducible assumption
  | with_reducible apply PolyBounded.const
  | with_reducible apply PolyBounded.add <;> small_arith
  | with_reducible apply PolyBounded.mul <;> small_arith
  | with_reducible apply PolyBounded.pow <;> small_arith)

macro_rules
  | `(tactic| lin_arith) => `(tactic|
  first
  | with_reducible assumption
  | with_reducible apply LinBig.literal
  | with_reducible apply LinCols.constant
  | (with_reducible apply LinBig.of_small; small_arith)
  | with_reducible apply LinBig.dartBase <;> lin_arith
  | with_reducible apply LinBig.add <;> lin_arith
  | (with_reducible apply LinBig.mul_small_left; small_arith; lin_arith)
  | (with_reducible apply LinBig.mul_small_right; lin_arith; small_arith)
  | with_reducible apply LinDim.literal
  | with_reducible apply LinDim.add <;> lin_arith
  | with_reducible apply LinDim.add_right <;> lin_arith
  | with_reducible apply LinDim.span <;> with_reducible assumption
  | with_reducible apply LinCols.append <;> lin_arith
  | with_reducible apply LinCols.snoc <;> lin_arith
  | with_reducible apply LinCols.cons <;> lin_arith)

/-! ### Part 2: Linear-in-`B` bounds for shrinking, refresh, and decision banks -/

private theorem lin_arena {α : Type} {B S : α → ℕ} (j out : ℕ) {n r base : α → ℕ}
    (hn : PolyBounded S n) (hr : LinDim B S r) (hb : LinBig B S base) :
    LinArena B S (fun x => arena (n x) j (r x) out (base x)) := by
  have eq : (fun x => arena (n x) j (r x) out (base x)) =
      (fun x => ArenaSetup.layout (ArenaSetup.scales j out) (n x * 2 ^ r x) (base x)) :=
    funext fun _ => (ArenaSetup.layout_eq ..).symm
  rw [eq]
  have hProd : LinBig B S (fun x => n x * 2 ^ r x) := LinBig.mul_small_left hn hr.span
  constructor <;> dsimp only [ArenaSetup.layout] <;> lin_arith

private theorem lin_lanes {α : Type} {B S : α → ℕ} (port : ℕ) (js : List ℕ) {r : α → ℕ}
    (hr : LinDim B S r) : LinDim B S (fun x => laneBits port (r x) js) := by
  have eq : (fun x => laneBits port (r x) js) = (fun x => laneBits port 0 js + r x) :=
    funext fun _ => laneBits_eq ..
  rw [eq]
  exact LinDim.add (laneBits port 0 js) hr

private theorem lin_shrinkBits {α : Type} {B S : α → ℕ} (j : ℕ) {r : α → ℕ}
    (hr : LinDim B S r) : LinDim B S (fun x => shrinkBits j (r x)) := by
  dsimp only [shrinkBits]
  lin_arith

private theorem lin_advance {α K : Type} {B S : α → ℕ} (Sgrid : ShrinkGrid K) (j next : ℕ)
    {c : α → Cursor} {n tail : α → ℕ}
    (hc : LinCursor B S c) (hn : PolyBounded S n) (ht : LinDim B S tail) :
    LinCursor B S (fun x => advance Sgrid (c x) (n x) j next (tail x)) := by
  have hr := lin_shrinkBits next ht
  obtain ⟨_, base, width, guesses, bound⟩ := hc
  obtain ⟨motifs, _, _, count, _, widths, routes⟩ := lin_arena j (2 ^ next) hn hr base
  refine ⟨?_, ?_, widths, ?_, ?_⟩
  · constructor <;> dsimp only [advance, NativeChildGraph.rawGraph, NativeNextLabels.output,
      NativeNextLabels.labelBase, Arrays.toTables] <;> lin_arith
  · dsimp only [advance, NativeChildGraph.rawGraph, NativeNextLabels.frontier,
      NativeNextLabels.scratchBase, NativeNextLabels.labelBase]; lin_arith
  · dsimp only [advance]; lin_arith
  · dsimp only [advance]; small_arith

private theorem lin_arcBank {α : Type} {B S : α → ℕ} (j : ℕ) {G : α → Tables}
    {r count base : α → ℕ} (hg : LinGraph B S G) (hr : LinDim B S r)
    (hc : LinBig B S count) (hb : LinBig B S base) :
    LinCols B S (fun x => (NativeArc.initial (G x) j (r x) 0 (count x) (base x)
      (fun _ => 0)).regs) := by
  obtain ⟨colors, offsets, targets, shifts⟩ := hg
  have hrVal : LinBig B S r := LinBig.of_small hr.val
  have hrSpan : LinBig B S (fun x => 2 ^ r x) := hr.span
  have hSB := (lin_shrinkBits j hr).span
  intro i
  dsimp only [NativeArc.initial]
  by_cases zero : i = 0
  · simp only [ite_eq_left zero]; lin_arith
  by_cases small : i.val < 15
  · simp only [ite_eq_right zero, dite_eq_left small]
    exact LinCols.apply (⟨i.val, small⟩ : Fin 15) (by lin_arith)
  by_cases atCount : i = 15
  · simpa only [ite_eq_right zero, dite_eq_right small, ite_eq_left atCount] using hc
  by_cases atBase : i = 16
  · simpa only [ite_eq_right zero, dite_eq_right small, ite_eq_right atCount,
      ite_eq_left atBase] using hb
  simp only [ite_eq_right zero, dite_eq_right small, ite_eq_right atCount, ite_eq_right atBase]
  lin_arith

private theorem lin_sortBank {α : Type} {B S : α → ℕ} (k : ℕ) {R : ℕ}
    {src dst base : α → ℕ} {start : α → Data R}
    (hs : LinBig B S src) (hd : LinBig B S dst) (hb : LinBig B S base)
    (args : LinCols B S (fun x => (start x).regs)) :
    LinCols B S (fun x => (NativeKeySort.initial k (src x) (dst x) (base x) (start x)).regs) := by
  dsimp only [NativeKeySort.initial]
  apply LinCols.append args
  apply LinCols.append _ (LinCols.constant _)
  apply LinCols.snoc _ hb
  intro i
  fin_cases i
  · exact hd
  · exact hs
  · exact LinBig.literal 2
  · exact LinBig.literal 0
  · exact hb

private theorem lin_pieceBank {α : Type} {B S : α → ℕ} (k j : ℕ) {G : α → Tables}
    {n r base wb : α → ℕ} (hg : LinGraph B S G) (hn : PolyBounded S n) (hr : LinDim B S r)
    (hb : LinBig B S base) (hw : LinBig B S wb) :
    LinCols B S (fun x => (NativePieceTable.initial k (G x) (n x) j (r x) (base x) (wb x)
      (fun _ => 0)).regs) := by
  have hSB := (lin_shrinkBits j hr).span
  have hSrc : LinBig B S (fun x => arcCount (n x) j (r x)) := by
    dsimp only [arcCount]; lin_arith
  have hDst : LinBig B S (fun x => bundleCount (n x) j (r x)) := by
    dsimp only [bundleCount]; lin_arith
  have hOrd : LinCols B S (fun x =>
      (NativeOrdered.initial k (G x) (n x) j (r x) (base x) (fun _ => 0)).regs) := by
    dsimp only [NativeOrdered.initial, NativeOrdered.banks]
    apply LinCols.append
    · apply LinCols.append
      · exact lin_sortBank k hSrc hDst hb (lin_arcBank j hg hr hSrc hb)
      · exact lin_arcBank j hg hr hSrc (by lin_arith)
    · dsimp only [NativeOrdered.scatterRegs]; lin_arith
  dsimp only [NativePieceTable.initial, NativeOrdered.banks]
  apply LinCols.append hOrd
  dsimp only [NativePieceTable.regs, bundleCount, arcCount]
  lin_arith

private theorem lin_dartBank {α : Type} {B S : α → ℕ} (k j out : ℕ) (flag : Bool)
    {G : α → Tables} {n r positions arcs slots desc base : α → ℕ}
    (hg : LinGraph B S G) (hn : PolyBounded S n) (hr : LinDim B S r)
    (hp : LinBig B S positions) (ha : LinBig B S arcs)
    (hs : LinBig B S slots) (hd : LinBig B S desc) (hb : LinBig B S base) :
    LinCols B S (fun x => (NativeChildDartTable.initial k (n x) j (r x) out (positions x)
      (arcs x) (slots x) (desc x) (base x) (G x) flag (fun _ => 0)).regs) := by
  obtain ⟨colors, offsets, targets, shifts⟩ := hg
  have hSB := (lin_shrinkBits j hr).span
  have hOwn : LinCols B S (fun x =>
      (NativeOwner.queryInitial (G x) j (r x) flag 0 (fun _ => 0)).regs) := by
    dsimp only [NativeOwner.queryInitial]
    apply LinCols.update _ _ (LinBig.literal _)
    apply LinCols.update _ _ (LinBig.literal _)
    lin_arith
  have hEnd : LinCols B S (fun x =>
      (NativeEndpointRows.publicInitial (G x) j (r x) flag (arcs x)
        (slots x) (desc x) (base x) (fun _ => 0)).regs) := by
    dsimp only [NativeEndpointRows.publicInitial]
    apply LinCols.append (LinCols.constant _)
    apply LinCols.append
    · exact fun i => hOwn (i.castAdd 3)
    · lin_arith
  have hSlotR : ∀ {ord key : α → ℕ}, LinBig B S ord → LinBig B S key →
      LinCols B S (fun x => (NativeGatheredSlotRanks.initial (n x) j (r x) out (arcs x)
        (slots x) (desc x) (ord x) (key x) (fun _ => 0)).regs) := by
    intro ord key hOrd hKey
    dsimp only [NativeGatheredSlotRanks.initial, NativeChildSlotKeyRows.initial,
      NativeChildSlotKeyRow.initial, NativeChildSlotComparison.initial,
      GroupedRanks.initial, arcCount]
    lin_arith
  dsimp only [NativeChildDartTable.initial, NativeOrdered.banks, NativeChildRankProducer.initial]
  apply LinCols.append
  · apply LinCols.append
    · exact lin_sortBank k ha hp hb hEnd
    · exact hSlotR (by lin_arith) (by lin_arith)
  · dsimp only [NativeRankedAddresses.initial, NativeChildDartTable.dartBase,
      NativeChildRankProducer.rankBase]
    lin_arith

private theorem lin_child {α : Type} {B S : α → ℕ} (k₁ k₂ j out : ℕ) (flag : Bool)
    {G : α → Tables} {n r slots desc base : α → ℕ}
    (hg : LinGraph B S G) (hn : PolyBounded S n) (hr : LinDim B S r)
    (hs : LinBig B S slots) (hd : LinBig B S desc) (hb : LinBig B S base) :
    let nodes := fun x => n x * 2 ^ tagBits (2 ^ j)
    let positions := fun x => nodes x * 2 ^ r x
    let arcs := fun x => nodes x * out * 2 ^ r x
    let src := fun x => NativeChildDartTable.dartBase (base x) (positions x) (arcs x)
    LinCols B S (fun x =>
      let bank := fun k b => (NativeChildDartTable.initial k (n x) j (r x) out (positions x)
        (arcs x) (slots x) (desc x) b (G x) flag (fun _ => 0)).regs
      Fin.append (bank k₁ (base x)) (bank k₂ (src x + arcs x))) := by
  intro nodes positions arcs src
  have hNodes : PolyBounded S nodes := hn.mul (.const _)
  have hPos : LinBig B S positions := LinBig.mul_small_left hNodes hr.span
  have hArcs : LinBig B S arcs := LinBig.mul_small_left (hNodes.mul (.const out)) hr.span
  have hSrc : LinBig B S src := hb.dartBase hPos hArcs
  apply LinCols.append
  · exact lin_dartBank k₁ j out flag hg hn hr hPos hArcs hs hd hb
  · exact lin_dartBank k₂ j out flag hg hn hr hPos hArcs hs hd (hSrc.add hArcs)

private theorem lin_interiorChild {α : Type} {B S : α → ℕ} (k₁ k₂ j next : ℕ) (flag : Bool)
    {G : α → Tables} {n tail slots desc base : α → ℕ}
    (hg : LinGraph B S G) (hn : PolyBounded S n) (ht : LinDim B S tail)
    (hs : LinBig B S slots) (hd : LinBig B S desc) (hb : LinBig B S base) :
    LinCols B S (fun x => (NativeShrinkTransition.childInitial k₁ k₂ (n x) j next (tail x)
      (slots x) (desc x) (base x) (G x) flag (fun _ => 0)).regs) := by
  have hR := lin_shrinkBits next ht
  dsimp only [NativeShrinkTransition.childInitial, NativeOrdered.banks]
  apply LinCols.append
  · apply LinCols.append (lin_child k₁ k₂ j (2 ^ next) flag hg hn hR hs hd hb)
    dsimp only [NativeNumberedChild.initial, NativeChildScatter.initial, NativeRoutedBase.initial,
      NativeChildGraph.rawGraph, NativeOrdered.banks]
    have hSB := hR.span
    lin_arith
  · dsimp only [NativeNextLabels.initial, NativeIncidences.initial, NativeBaseColors.initial,
      NativeOffsets.initial, NativeNextLabels.coloring, NativeNextLabels.scratchBase,
      NativeNextLabels.output, NativeNextLabels.labelBase, NativeChildGraph.rawGraph]
    lin_arith

private theorem lin_terminalChild {α : Type} {B S : α → ℕ} (k₁ k₂ j out : ℕ) (flag : Bool)
    {G : α → Tables} {n r slots desc base : α → ℕ}
    (hg : LinGraph B S G) (hn : PolyBounded S n) (hr : LinDim B S r)
    (hs : LinBig B S slots) (hd : LinBig B S desc) (hb : LinBig B S base) :
    LinCols B S (fun x => (NativeTerminalTransition.childInitial k₁ k₂ (n x) j (r x) out
      (slots x) (desc x) (base x) (G x) flag (fun _ => 0)).regs) := by
  dsimp only [NativeTerminalTransition.childInitial, NativeOrdered.banks]
  apply LinCols.append (lin_child k₁ k₂ j out flag hg hn hr hs hd hb)
  dsimp only [NativeChildScatter.initial, NativeRoutedBase.initial, NativeOrdered.banks]
  lin_arith

private theorem lin_admissionBank {α K : Type} {B S : α → ℕ} (Sgrid : ShrinkGrid K)
    {m desc guesses shapes widths : α → ℕ}
    (hm : LinBig B S m) (hd : LinBig B S desc) (hg : LinBig B S guesses)
    (hs : LinBig B S shapes) (hw : LinBig B S widths) :
    LinCols B S (fun x => NativeGraphAdmission.regs Sgrid (m x)
      ⟨desc x, guesses x, shapes x, widths x⟩) := by
  intro i
  by_cases inside : i.val - 38 < 11
  · simp only [NativeGraphAdmission.regs, inside, ↓reduceDIte, NativePayloadLevel.arguments]
    exact LinCols.apply (⟨i.val - 38, inside⟩ : Fin 11) (by lin_arith)
  · simp only [NativeGraphAdmission.regs, inside, ↓reduceDIte]
    lin_arith

private theorem lin_slotBank {α : Type} {B S : α → ℕ} (j out : ℕ) (first : Bool)
    {n r wb table dst : α → ℕ} (hn : PolyBounded S n) (hr : LinDim B S r)
    (hw : LinBig B S wb) (ht : LinBig B S table) (hd : LinBig B S dst) :
    LinCols B S (fun x => NativeSlotTable.arguments (n x) j (r x) out first (wb x) (table x)
      (dst x)) := by
  intro i
  by_cases inside : i.val - 29 < 9
  · simp only [NativeSlotTable.arguments, inside, ↓reduceDIte]
    have hBun : LinBig B S (fun x => bundleCount (n x) j (r x)) := by
      dsimp only [bundleCount]; lin_arith
    exact LinCols.apply (⟨i.val - 29, inside⟩ : Fin 9) (by lin_arith)
  · simp only [NativeSlotTable.arguments, inside, ↓reduceDIte]
    lin_arith

private theorem lin_prefixBank {α K : Type} {B S : α → ℕ} (Sgrid : ShrinkGrid K) (p : Params)
    (j out : ℕ) {c : α → Cursor} {n r shapes : α → ℕ}
    (hc : LinCursor B S c) (hn : PolyBounded S n) (hr : LinDim B S r)
    (hs : LinBig B S shapes) :
    LinCols B S (fun x => (prefixState Sgrid p (c x) (n x) j (r x) out (shapes x)
      (fun _ => 0)).regs) := by
  obtain ⟨graph, base, width, guesses, _⟩ := hc
  obtain ⟨motifs, desc, slots, _, _, _, _⟩ := lin_arena j out hn hr base
  dsimp only [prefixState, NativeSelectedSlots.initial, NativeOrdered.banks,
    NativeSelectedSlots.params]
  apply LinCols.append
  · apply LinCols.append
    · apply LinCols.append
      · apply LinCols.append (lin_pieceBank p.k j graph hn hr base width)
        exact lin_admissionBank Sgrid motifs desc guesses hs (by lin_arith)
      · lin_arith
    · lin_arith
  · apply LinCols.append <;> exact lin_slotBank j out _ hn hr (by lin_arith) (by lin_arith)
      (by lin_arith)

private theorem lin_decPrefixBank {α K : Type} {B S : α → ℕ} (Sgrid : ShrinkGrid K) (k j out : ℕ)
    {c : α → Cursor} {n r shapes : α → ℕ}
    (hc : LinCursor B S c) (hn : PolyBounded S n) (hr : LinDim B S r)
    (hs : LinBig B S shapes) :
    LinCols B S (fun x => (NativeDecidingGraph.initial k Sgrid (c x) (n x) j (r x) out
      (shapes x) (fun _ => 0)).regs) := by
  obtain ⟨graph, base, width, guesses, _⟩ := hc
  obtain ⟨motifs, desc, slots, _, _, _, _⟩ := lin_arena j out hn hr base
  dsimp only [NativeDecidingGraph.initial, NativeDecidingSlots.start,
    NativeSelectedSlots.initial, NativeOrdered.banks, NativeSelectedSlots.params]
  apply LinCols.append
  · apply LinCols.append (lin_pieceBank k j graph hn hr base width)
    exact lin_admissionBank Sgrid motifs desc guesses hs (by lin_arith)
  · apply LinCols.append
    · apply LinCols.append
      · apply LinCols.append
        · lin_arith
        · dsimp only [bundleCount]; lin_arith
      · lin_arith
    · apply LinCols.append <;> exact lin_slotBank j out _ hn hr (by lin_arith) (by lin_arith)
        (by lin_arith)

/-- The shrinking and deciding passes follow the same degree list, with different
prefix registers. At each step they share the child banks and the next cursor. -/
private theorem lin_arguments {α K : Type} {B S : α → ℕ} (Sgrid : ShrinkGrid K) (i t : Params)
    (port : ℕ) (js : List ℕ) (j : ℕ) {c : α → Cursor} {n suffix shapes : α → ℕ}
    (hc : LinCursor B S c) (hn : PolyBounded S n) (hr : LinDim B S suffix)
    (hs : LinBig B S shapes) :
    LinCols B S (fun x => arguments Sgrid i t port (suffix x) (shapes x) js (n x) j (c x)) ∧
    LinCols B S (fun x => args Sgrid i t port (suffix x) (shapes x) js (n x) j (c x)) := by
  induction js generalizing c n j with
  | nil =>
    have dim := LinDim.add port hr
    obtain ⟨_, desc, slots, _, ranks, _, _⟩ := lin_arena j (2 ^ port) hn dim hc.base
    dsimp only [arguments, terminalState, args, NativeDecidingGraph.Terminal.state,
      NativeOrdered.banks]
    refine ⟨LinCols.append (lin_prefixBank Sgrid t j _ hc hn dim hs) ?_,
      LinCols.append (lin_decPrefixBank Sgrid t.k j _ hc hn dim hs) ?_⟩
    all_goals
      apply LinCols.append <;>
        exact lin_terminalChild _ _ _ _ _ hc.graph hn dim slots desc ranks
  | cons next js ih =>
    have tail := lin_lanes port js hr
    have dim := lin_shrinkBits next tail
    obtain ⟨_, desc, slots, _, ranks, _, _⟩ := lin_arena j (2 ^ next) hn dim hc.base
    obtain ⟨shrink, decision⟩ := ih next (lin_advance Sgrid j next hc hn tail) (hn.mul (.const _))
    dsimp only [arguments, interiorState, args, NativeDecidingGraph.Interior.state,
      NativeOrdered.banks]
    refine ⟨LinCols.append (LinCols.append (lin_prefixBank Sgrid i j _ hc hn dim hs) ?_) shrink,
      LinCols.append (LinCols.append (lin_decPrefixBank Sgrid i.k j _ hc hn dim hs) ?_) decision⟩
    all_goals
      apply LinCols.append <;>
        exact lin_interiorChild _ _ _ _ _ hc.graph hn tail slots desc ranks

private theorem lin_decision_bank {α K D : Type} [Fintype D] {B S : α → ℕ} (T : BlockTables K D)
    (i t : Params) {f : α → FrameLayout}
    (hn : PolyBounded S (fun x => (f x).n))
    (hr : LinDim B S (fun x => (f x).suffix))
    (hraw : LinBig B S (fun x => (f x).raw))
    (hshapes : LinBig B S (fun x => (f x).shapes))
    (hc : LinCursor B S (fun x => (f x).cursor)) :
    LinCols B S (fun x => (initialState T i t (f x) (fun _ => 0)).regs) := by
  let p := TerminalArena.plan T.port T.degrees.tail (T.degrees.headD T.port)
  have hNodes : PolyBounded S (fun x => (f x).nodes T) := by
    have eq : (fun x => (f x).nodes T) =
        (fun x => (f x).n * beforeRefresh T.degrees.tail (2 ^ tagBits T.degree)) :=
      funext fun x => beforeRefresh_scale T.degrees.tail (f x).n _
    rw [eq]; small_arith
  have hBase := hc.base
  have hAtBase : LinBig B S (fun x => p.base (f x).n (f x).suffix (f x).cursor.base) := by
    dsimp only [TerminalArena.Plan.base]; lin_arith
  have hArena : LinArena B S (fun x => (f x).arena T) := by
    have eq : (fun x => (f x).arena T) = fun x =>
        arena ((f x).n * p.nodes) p.degree (T.port + (f x).suffix) (2 ^ T.port)
          (p.base (f x).n (f x).suffix (f x).cursor.base) :=
      funext fun _ => TerminalArena.finalArena_eq ..
    rw [eq]
    exact lin_arena _ _ (hn.mul (.const _)) (LinDim.add _ hr) hAtBase
  obtain ⟨_, _, _, hCount, _, hWidths, hRoutes⟩ := hArena
  have hWB := hc.widthBound
  have hSuf := hr.span
  have hPortSuf := (LinDim.add T.port hr).span
  have hMid : PolyBounded S (fun x => middleBound T (f x)) := by
    dsimp only [middleBound]; small_arith
  have hScan : LinCols B S (fun x =>
      let a := (f x).arena T
      let nodes := (f x).nodes T
      (RefreshNumbering.NativeGraphAdmission.initial (refreshArrays a) nodes T.port (f x).suffix
        T.resolution T.power T.degree T.portCharge (Fintype.card D) (middleBound T (f x))
        (f x).raw (refreshCopies a nodes (f x).suffix) (refreshDemands a nodes (f x).suffix)
        T.portRate (fun _ => 0)).regs) := by
    dsimp only [RefreshNumbering.NativeGraphAdmission.initial, NativeShape.initial,
      LeafProcessor.clearInput, NativeRegionScan.initial, NativeGridCopies.initial,
      NativeDemandTable.initial, NativeAdmissionLoop.initial, NativeAdmissionLoop.Layout.row,
      NativeTableAdmission.initial, NativeRegionAdmission.initial, NativeScore.initial,
      refreshCopies, refreshDemands, refreshArrays, NativeRefreshDecoder.layout,
      NativeOrdered.banks]
    lin_arith
  have hWriter : LinCols B S (fun x => (f x).refreshWords T) := by
    dsimp only [FrameLayout.refreshWords, FrameLayout.work, workspace,
      NativePortTables.handoffInitial, NativePortTables.initial, NativePortTables.writerInput,
      NativeShape.handoffInitial, NativeShape.initial, NativeShape.scanArrays,
      LeafProcessor.clearInput, NativeRegionScan.initial, NativeGridCopies.initial,
      NativeIndexedPayload.handoffInitial, NativeIndexedPayload.initial,
      NativeIndexedPayload.copyRegs, NativeSelectedHeaders.initial, NativeHandoff.initial,
      NativeWidths.initial, NativeRoute.initial, NativeOrdered.banks]
    lin_arith
  dsimp only [initialState, NativeOrdered.banks]
  apply LinCols.append _ hWriter
  apply LinCols.append _ hScan
  exact (lin_arguments T.grid i t T.port T.degrees.tail
    (T.degrees.headD T.port) hc hn hr hshapes).2

private theorem lin_label_bank {α : Type} {B S : α → ℕ} (j : ℕ)
    {n r routes base : α → ℕ}
    (hn : PolyBounded S n) (hr : LinDim B S r)
    (hRoutes : LinBig B S routes) (hBase : LinBig B S base) :
    LinCols B S (fun x => labelRegs (n x) j (r x) (routes x) (base x)) := by
  have hSB := (lin_shrinkBits j hr).span
  dsimp only [labelRegs, NativeNextLabels.routeInitial, NativeRoutedBase.initial,
    NativeNextLabels.initial, NativeIncidences.initial, NativeBaseColors.initial,
    NativeOffsets.initial, NativeNextLabels.coloring, NativeNextLabels.scratchBase,
    NativeNextLabels.output, NativeNextLabels.labelBase, NativeChildGraph.rawGraph,
    NativeOrdered.banks]
  lin_arith

/-! ### Part 3: Shifted clock, layout stages, max width, and `shiftedBound` -/

/-- Exact analogue of `DecisionRoot.clock_le` for the `workBase`-shifted `decisionClock`. -/
theorem shifted_decisionClock_le {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) (i t : Params) (per workBase r k W : ℕ) :
    decisionClock T i t per workBase r k W ≤
      T.inputLanes r (k + 1) * 2 ^ T.inputLanes r (k + 1) *
        DecisionRoot.ticksPerPosition T i t per W := by
  let d := k + 1
  let h := T.inputLanes r d
  let s := shiftedState T i t workBase r d W
  let V := h * 2 ^ h
  let j := T.degrees.headD T.port
  let grid := 3 * ((T.grid.resolution + 1) * (T.grid.resolution + 1)) + 1
  let b := stageBits T W
  let g := growthBits T
  let unit := visitUnit T i t + 2
  let packed := (5 * b + 82 + 5 * g) +
    (11 * (2 * (guessUnit T + indexUnit T) * (b + g)) +
      16 * (2 * selectionUnit T i t) + 67 + unit)
  have pos : 0 < h := Nat.zero_lt_two.trans_le (T.inputLanes_two_le v r d (Nat.zero_lt_succ k))
  have depth : d ≤ V := depth_le_volume T v r k
  have one : 1 ≤ V := (Nat.zero_lt_succ k).trans_le depth
  have old := iterationClock_le T i t r s.shapes d h pos v.positions.le s.cursor s.raw
  have pack := generatedPackedClock_le T v i t r k W unit
  have body : (5 * (b + d * g) + 80) * d + 2 +
      (BitInput.cost T r d h W + 61 * d + 2 +
        (iterationClock T i t r s.shapes d h s.cursor s.raw + (2 * rowSize T i t + 8) * d + 2)) ≤
      V * packed := (Nat.add_le_add_left (Nat.add_le_add_left old _) _).trans pack
  have boot := rootTime_le h j pos
  have cells : grid ≤ V * grid := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right grid one
  have rows : per * d + 3 ≤ V * (per + 3) := by
    have count : per * d ≤ V * per := by
      rw [Nat.mul_comm per d]; exact Nat.mul_le_mul_right per depth
    have fixed : 3 ≤ V * 3 := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right 3 one
    exact (Nat.add_le_add count fixed).trans_eq (Nat.mul_add ..).symm
  change grid + rootTime h j + ((5 * (b + d * g) + 80) * d + 2 + (per * d + 3) +
    (BitInput.cost T r d h W + 61 * d + 2 +
      (iterationClock T i t r s.shapes d h s.cursor s.raw + (2 * rowSize T i t + 8) * d + 2))) ≤
    V * (grid + (26 * 2 ^ j + nextGraphTime 1 j + 2) + (per + 3) + packed)
  change rootTime h j ≤ V * (26 * 2 ^ j + nextGraphTime 1 j + 2) at boot
  calc _ = grid + rootTime h j + (per * d + 3) +
          ((5 * (b + d * g) + 80) * d + 2 + (BitInput.cost T r d h W + 61 * d + 2 +
            (iterationClock T i t r s.shapes d h s.cursor s.raw +
              (2 * rowSize T i t + 8) * d + 2))) := by ac_rfl
    _ ≤ V * grid + V * (26 * 2 ^ j + nextGraphTime 1 j + 2) + V * (per + 3) + V * packed :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cells boot) rows) body
    _ = _ := by simp only [Nat.mul_add]

private theorem blockMaxWidth_le {K : Type} (Sgrid : ShrinkGrid K) (port suffix : ℕ) :
    ∀ (js : List ℕ) (n : ℕ) (c : Cursor),
      blockMaxWidth Sgrid port suffix js n c ≤
        (Sgrid.fieldFactor + 1) ^ js.length * (c.widthBound + 1)
  | [], _, _ => Nat.zero_le _
  | j :: js, n, c => by
    unfold blockMaxWidth
    apply max_le
    · have h1 : Sgrid.fieldFactor ≤ (Sgrid.fieldFactor + 1) ^ (j :: js).length := by
        calc Sgrid.fieldFactor ≤ Sgrid.fieldFactor + 1 := Nat.le_succ _
          _ = (Sgrid.fieldFactor + 1) ^ 1 := (pow_one _).symm
          _ ≤ (Sgrid.fieldFactor + 1) ^ (j :: js).length :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (by simp)
      calc (c.widthBound + 1) * Sgrid.fieldFactor
          = Sgrid.fieldFactor * (c.widthBound + 1) := Nat.mul_comm ..
        _ ≤ (Sgrid.fieldFactor + 1) ^ (j :: js).length * (c.widthBound + 1) :=
            Nat.mul_le_mul_right _ h1
    · have ih := blockMaxWidth_le Sgrid port suffix js (n * 2 ^ tagBits (2 ^ j))
        (advance Sgrid c n j (js.headD port) (laneBits port suffix js.tail))
      have hwb : (advance Sgrid c n j (js.headD port)
          (laneBits port suffix js.tail)).widthBound + 1 ≤
          (Sgrid.fieldFactor + 1) * (c.widthBound + 1) := by
        change (c.widthBound + 1) * Sgrid.fieldFactor + 1 ≤ _
        have : 1 ≤ c.widthBound + 1 := Nat.succ_pos _
        nlinarith
      calc blockMaxWidth Sgrid port suffix js _ _
          ≤ (Sgrid.fieldFactor + 1) ^ js.length *
              ((advance Sgrid c n j (js.headD port)
                (laneBits port suffix js.tail)).widthBound + 1) := ih
        _ ≤ (Sgrid.fieldFactor + 1) ^ js.length *
              ((Sgrid.fieldFactor + 1) * (c.widthBound + 1)) :=
            Nat.mul_le_mul_left _ hwb
        _ = (Sgrid.fieldFactor + 1) ^ (j :: js).length * (c.widthBound + 1) := by
            simp only [List.length_cons, pow_succ]; ring

private theorem iterationMaxWidth_le {K D : Type} [Fintype D] (T : BlockTables K D)
    (r shapes : ℕ) : ∀ (depth n : ℕ) (c : Cursor) (raw : ℕ),
      iterationMaxWidth T r shapes depth n c raw ≤ Capacity.width T depth c.widthBound
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, n, c, raw => by
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    unfold iterationMaxWidth
    apply max_le
    · have h1 := blockMaxWidth_le T.grid T.port f.suffix T.degrees n c
      have hfg : (T.grid.fieldFactor + 1) ^ T.degrees.length ≤ T.fieldGrowth := by
        unfold BlockTables.fieldGrowth
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hpow : T.fieldGrowth ≤ (T.fieldGrowth + 1) ^ (k + 1) := by
        calc T.fieldGrowth ≤ T.fieldGrowth + 1 := Nat.le_succ _
          _ = (T.fieldGrowth + 1) ^ 1 := (pow_one _).symm
          _ ≤ (T.fieldGrowth + 1) ^ (k + 1) := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
      exact h1.trans (Nat.mul_le_mul_right _ (hfg.trans hpow))
    · have ih := iterationMaxWidth_le T r shapes k (T.nextBases n)
        (f.nextCursor T (T.nextBases n)) (raw + f.indexWords T)
      have hwb : (f.nextCursor T (T.nextBases n)).widthBound + 1 ≤
          (T.fieldGrowth + 1) * (c.widthBound + 1) := by
        change T.fieldGrowth * (c.widthBound + 1) + 1 ≤ _
        have : 1 ≤ c.widthBound + 1 := Nat.succ_pos _
        nlinarith
      calc iterationMaxWidth T r shapes k _ _ _
          ≤ (T.fieldGrowth + 1) ^ k * ((f.nextCursor T (T.nextBases n)).widthBound + 1) := ih
        _ ≤ (T.fieldGrowth + 1) ^ k * ((T.fieldGrowth + 1) * (c.widthBound + 1)) :=
            Nat.mul_le_mul_left _ hwb
        _ = (T.fieldGrowth + 1) ^ (k + 1) * (c.widthBound + 1) := by rw [pow_succ]; ring

private def blockMotifUnit (port : ℕ) : List ℕ → ℕ
  | [] => 0
  | j :: js =>
      2 ^ j * 2 ^ tagBits (2 ^ j) * 2 ^ laneBits port 0 js * (3 * quarter (2 ^ j)) +
        2 ^ tagBits (2 ^ j) * blockMotifUnit port js

private theorem blockLayoutStages_motifs_sum_le {K : Type} (Sgrid : ShrinkGrid K)
    (port suffix : ℕ) : ∀ (js : List ℕ) (n : ℕ) (c : Cursor),
      ((blockLayoutStages Sgrid port suffix js n c).map Prod.snd).sum ≤
        n * 2 ^ suffix * blockMotifUnit port js
  | [], _, _ => by simp [blockLayoutStages, blockMotifUnit]
  | j :: js, n, c => by
    simp only [blockLayoutStages, List.map_cons, List.sum_cons, blockMotifUnit]
    have hHead : (arena n j (laneBits port suffix js) (2 ^ js.headD port) c.base).motifs =
        n * 2 ^ suffix *
          (2 ^ j * 2 ^ tagBits (2 ^ j) * 2 ^ laneBits port 0 js * (3 * quarter (2 ^ j))) := by
      dsimp only [arena, bundleCount]
      rw [laneBits_eq port suffix js, pow_add]
      ring
    have ih := blockLayoutStages_motifs_sum_le Sgrid port suffix js (n * 2 ^ tagBits (2 ^ j))
      (advance Sgrid c n j (js.headD port) (laneBits port suffix js.tail))
    rw [hHead]
    calc _ ≤ n * 2 ^ suffix *
              (2 ^ j * 2 ^ tagBits (2 ^ j) * 2 ^ laneBits port 0 js * (3 * quarter (2 ^ j))) +
            n * 2 ^ tagBits (2 ^ j) * 2 ^ suffix * blockMotifUnit port js :=
          Nat.add_le_add_left ih _
      _ = n * 2 ^ suffix *
            (2 ^ j * 2 ^ tagBits (2 ^ j) * 2 ^ laneBits port 0 js * (3 * quarter (2 ^ j)) +
              2 ^ tagBits (2 ^ j) * blockMotifUnit port js) := by ring

private theorem iterationLayoutStages_motifs_sum_le {K D : Type} [Field K] [Fintype D]
    [DecidableEq D] (T : BlockTables K D) (v : T.Valid) (r shapes : ℕ) :
    ∀ (depth n : ℕ) (c : Cursor) (raw : ℕ),
      ((iterationLayoutStages T r shapes depth n c raw).map Prod.snd).sum ≤
        n * 2 ^ T.inputLanes r depth * blockMotifUnit T.port T.degrees
  | 0, _, _, _ => by simp [iterationLayoutStages]
  | k + 1, n, c, raw => by
    let f : FrameLayout := ⟨n, T.inputLanes r k, c, raw, shapes⟩
    simp only [iterationLayoutStages, List.map_append, List.sum_append]
    have hHead := blockLayoutStages_motifs_sum_le T.grid T.port f.suffix T.degrees n c
    have hTail := iterationLayoutStages_motifs_sum_le T v r shapes k (T.nextBases n)
      (f.nextCursor T (T.nextBases n)) (raw + f.indexWords T)
    have hGrow : n ≤ T.nextBases n := T.le_nextBases n
    have hHead' : n * 2 ^ f.suffix * blockMotifUnit T.port T.degrees ≤
        T.nextBases n * 2 ^ f.suffix * blockMotifUnit T.port T.degrees :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hGrow)
    have hSize : n * 2 ^ T.inputLanes r (k + 1) =
        T.nextBases n * 2 ^ f.suffix * divisor T.degrees := T.positions_eq n f.suffix
    have hDiv : 2 ≤ divisor T.degrees := v.positions.le
    calc _ ≤ T.nextBases n * 2 ^ f.suffix * blockMotifUnit T.port T.degrees +
            T.nextBases n * 2 ^ f.suffix * blockMotifUnit T.port T.degrees :=
          Nat.add_le_add (hHead.trans hHead') hTail
      _ = T.nextBases n * 2 ^ f.suffix * 2 * blockMotifUnit T.port T.degrees := by ring
      _ ≤ T.nextBases n * 2 ^ f.suffix * divisor T.degrees * blockMotifUnit T.port T.degrees :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hDiv)
      _ = n * 2 ^ T.inputLanes r (k + 1) * blockMotifUnit T.port T.degrees := by rw [← hSize]

private theorem arena_supply_end_le_routes (n j r out base : ℕ) :
    let a := arena n j r out base
    a.desc + a.motifs * 4 + 8 * a.motifs ≤ a.routes := by
  dsimp only [arena, NativeChildDartTable.dartBase, NativeChildRankProducer.rankBase]
  omega

private theorem blockLayoutStages_end_le {K : Type} (S : ShrinkGrid K) (port suffix : ℕ) :
    ∀ (js : List ℕ) (j n : ℕ) (c : Cursor) (p : ℕ × ℕ),
      p ∈ blockLayoutStages S port suffix (j :: js) n c →
      p.1 + 8 * p.2 ≤ (finalArena S port suffix js n j c).routes
  | [], j, n, c, p, hp => by
    rw [blockLayoutStages, blockLayoutStages] at hp
    simp only [List.mem_singleton] at hp
    rcases hp with rfl
    exact arena_supply_end_le_routes n j (laneBits port suffix []) (2 ^ port) c.base
  | next :: js, j, n, c, p, hp => by
    rw [blockLayoutStages] at hp
    rw [List.mem_cons] at hp
    rcases hp with rfl | hp
    · have h1 := arena_supply_end_le_routes n j (laneBits port suffix (next :: js))
        (2 ^ next) c.base
      have h2 := tapes_before_advance S c n j next (laneBits port suffix js)
      have h3 := (final_layout S port suffix js (n * 2 ^ tagBits (2 ^ j)) next
        (advance S c n j next (laneBits port suffix js))).2.2
      exact h1.trans ((Nat.le_add_right ..).trans (h2.trans h3))
    · exact blockLayoutStages_end_le S port suffix js next _ _ p hp

private theorem mem_iterationLayoutStages_exists_frame {K D : Type} [Fintype D]
    (T : BlockTables K D) (r shapes : ℕ) :
    ∀ (depth n : ℕ) (c : Cursor) (raw : ℕ) (p : ℕ × ℕ),
      p ∈ iterationLayoutStages T r shapes depth n c raw →
      ∃ x ∈ publicLayouts T r shapes depth n c raw,
        p ∈ blockLayoutStages T.grid T.port x.suffix T.degrees x.n x.cursor
  | 0, _, _, _, _, hp => by simp [iterationLayoutStages] at hp
  | k + 1, n, c, raw, p, hp => by
    simp only [iterationLayoutStages, List.mem_append] at hp
    rcases hp with hH | hT
    · exact ⟨⟨n, T.inputLanes r k, c, raw, shapes⟩, List.mem_cons_self, hH⟩
    · obtain ⟨x, hx, hpx⟩ := mem_iterationLayoutStages_exists_frame T r shapes k (T.nextBases n)
        (FrameLayout.nextCursor ⟨n, T.inputLanes r k, c, raw, shapes⟩ T (T.nextBases n))
        (raw + FrameLayout.indexWords ⟨n, T.inputLanes r k, c, raw, shapes⟩ T) p hT
      exact ⟨x, List.mem_cons_of_mem _ hx, hpx⟩

private theorem iterationLayoutStages_end_le {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) (r shapes : ℕ) (depth n : ℕ) (c : Cursor) (raw : ℕ)
    (hn : 0 < n) (p : ℕ × ℕ) (hp : p ∈ iterationLayoutStages T r shapes depth n c raw) :
    p.1 + 8 * p.2 ≤ Capacity.visitScale T r depth n c := by
  obtain ⟨x, hx, hpx⟩ := mem_iterationLayoutStages_exists_frame T r shapes depth n c raw p hp
  have hDeg : T.degrees = T.degrees.headD T.port :: T.degrees.tail := degrees_cons v
  have hpx' : p ∈ blockLayoutStages T.grid T.port x.suffix
      (T.degrees.headD T.port :: T.degrees.tail) x.n x.cursor := by rwa [← hDeg]
  have hEnd := blockLayoutStages_end_le T.grid T.port x.suffix T.degrees.tail
    (T.degrees.headD T.port) x.n x.cursor p hpx'
  have hFr : (x.arena T).routes ≤ x.frontier T :=
    (Nat.le_add_right ..).trans (Capacity.arenaEnd_le_frontier T x)
  have hNx : x.frontier T ≤ (x.nextCursor T (T.nextBases x.n)).base :=
    Capacity.frontier_le_next T x
  have hSch : (x.nextCursor T (T.nextBases x.n)).base ≤
      c.base + 2 * (n * 2 ^ T.inputLanes r depth) * Visit.Address.unit T :=
    Visit.Address.schedule_le T v r shapes depth n c raw hn x hx
  exact hEnd.trans (hFr.trans (hNx.trans (hSch.trans
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))))

private theorem publicLayouts_n_le {K D : Type} [Fintype D] (T : BlockTables K D)
    (r shapes : ℕ) : ∀ (depth n : ℕ) (c : Cursor) (raw : ℕ),
      ∀ x ∈ publicLayouts T r shapes depth n c raw, x.n ≤ T.outputBases depth n
  | 0, _, _, _, _, hx => by simp [publicLayouts] at hx
  | k + 1, n, c, raw, x, hx => by
    simp only [publicLayouts, List.mem_cons] at hx
    rcases hx with rfl | ht
    · exact T.le_outputBases (k + 1) n
    · exact publicLayouts_n_le T r shapes k (T.nextBases n) _ _ x ht

private theorem publicLayouts_suffix_le {K D : Type} [Fintype D] (T : BlockTables K D)
    (r shapes : ℕ) : ∀ (depth n : ℕ) (c : Cursor) (raw : ℕ),
      ∀ x ∈ publicLayouts T r shapes depth n c raw, x.suffix ≤ T.inputLanes r depth
  | 0, _, _, _, _, hx => by simp [publicLayouts] at hx
  | k + 1, n, c, raw, x, hx => by
    have hMono : T.inputLanes r k ≤ T.inputLanes r (k + 1) := by
      change T.inputLanes r k ≤ laneBits T.port (T.inputLanes r k) T.degrees
      rw [laneBits_eq]; omega
    simp only [publicLayouts, List.mem_cons] at hx
    rcases hx with rfl | ht
    · exact hMono
    · exact (publicLayouts_suffix_le T r shapes k _ _ _ x ht).trans hMono

private structure ShiftIn where
  workBase : ℕ
  suffix : ℕ
  k : ℕ
  port : ℕ

/-- Small dimensions depend polynomially on the public parameters. Register
values and addresses may also depend linearly on the volume. -/
private structure FrameLimits {K D : Type} [Fintype D] (T : BlockTables K D)
    (x : FrameLayout) (b s : ℕ) : Prop where
  nodes : x.n ≤ s
  suffix : x.suffix ≤ s
  width : x.cursor.widthBound ≤ s
  registers : Capacity.registerScale x ≤ b
  next : (x.nextCursor T (T.nextBases x.n)).base ≤ b
  raw : x.raw ≤ b

private theorem FrameLimits.mono {K D : Type} [Fintype D] {T : BlockTables K D}
    {x : FrameLayout} {b s g : ℕ} (h : FrameLimits T x b s) (hbg : b ≤ g) :
    FrameLimits T x g s :=
  ⟨h.nodes, h.suffix, h.width, h.registers.trans hbg, h.next.trans hbg, h.raw.trans hbg⟩

/-- Recover the cursor and the dimension information shared by both register banks. -/
private theorem lin_frame {α K D : Type} [Fintype D] (T : BlockTables K D)
    (B S : α → ℕ) (f : α → FrameLayout) (h : ∀ q, FrameLimits T (f q) (B q) (S q)) :
    PolyBounded S (fun q => (f q).n) ∧ LinDim B S (fun q => (f q).suffix) ∧
    LinCursor B S (fun q => (f q).cursor) ∧ LinBig B S (fun q => (f q).shapes) ∧
    LinBig B S (fun q => (f q).raw) ∧ LinBig B S (fun q => (f q).frontier T) := by
  have hIn : LinCols B S (fun q => LayoutForms.inputs (f q)) := fun j =>
    .input fun q => ((Finset.le_sup (f := LayoutForms.inputs (f q)) (Finset.mem_univ j)).trans
      (le_max_left ..)).trans (h q).registers
  exact ⟨.of_le (fun q => (h q).nodes),
    ⟨.of_le (fun q => (h q).suffix), .input (fun q => (le_max_right ..).trans (h q).registers)⟩,
    ⟨⟨hIn 7, hIn 8, hIn 9, hIn 10⟩, hIn 3, hIn 4, hIn 5, .of_le fun q => (h q).width⟩, hIn 2,
    .input (fun q => (h q).raw),
    .input (fun q => (Capacity.frontier_le_next T (f q)).trans (h q).next)⟩

private structure FrameBoundIn {K D : Type} [Fintype D] (T : BlockTables K D) where
  x : FrameLayout
  b : ℕ
  s : ℕ
  hn : 0 < x.n
  limits : FrameLimits T x b s

private theorem frameBounds_linBig {K D : Type} [Fintype D] (T : BlockTables K D)
    (i t : Params) :
    ∃ C e : ℕ, ∀ q : FrameBoundIn T,
      Capacity.largest (frameBounds T i t q.x) ≤ C * (q.b + 1) * (q.s + 1) ^ e := by
  let B : FrameBoundIn T → ℕ := fun q => q.b
  let S : FrameBoundIn T → ℕ := fun q => q.s
  obtain ⟨hn, hr, hc, hshapes, hraw, hfront⟩ :=
    lin_frame T B S FrameBoundIn.x FrameBoundIn.limits
  have hspan := hr.span
  have hsuf := hr.val
  have hwb := hc.widthBound
  have hnext : LinBig B S (fun q => (q.x.nextCursor T (T.nextBases q.x.n)).base) :=
    .input fun q => q.limits.next
  have hnodes : PolyBounded S (fun q => q.x.nodes T) := by
    have eq : (fun q : FrameBoundIn T => q.x.nodes T) =
        fun q => q.x.n * beforeRefresh T.degrees.tail (2 ^ tagBits T.degree) :=
      funext fun q => beforeRefresh_scale ..
    rw [eq]; small_arith
  have hshrink : LinBig B S (fun q => Capacity.largest (q.x.shrinkWords T i t)) := by
    apply LinCols.largest
    exact (lin_arguments T.grid i t T.port T.degrees.tail
      (T.degrees.headD T.port) hc hn hr hshapes).1
  have hroom : LinBig B S (fun q => Capacity.room T.grid T.port q.x.suffix T.degrees.tail q.x.n
      (T.degrees.headD T.port) q.x.cursor) := by
    have hBound : LinBig B S (fun q => q.x.frontier T +
        Capacity.kernelMass q.x.n q.x.suffix q.x.cursor.widthBound *
          Capacity.roomRate T.grid T.port T.degrees.tail (T.degrees.headD T.port)) := by
      dsimp only [Capacity.kernelMass, sq]
      have hV : LinBig B S (fun q => q.x.n * 2 ^ q.x.suffix) := LinBig.mul_small_left hn hspan
      lin_arith
    exact hBound.of_le fun q =>
      (Capacity.room_le T.grid T.port q.x.suffix T.degrees.tail q.x.n
        (T.degrees.headD T.port) q.x.cursor q.hn).trans
        (Nat.add_le_add_right (Capacity.arenaEnd_le_frontier T q.x) _)
  have hExt : LinBig B S (fun q =>
      2 ^ shrinkBits (T.degrees.headD T.port) (laneBits T.port q.x.suffix T.degrees.tail)) :=
    (lin_shrinkBits _ (lin_lanes T.port T.degrees.tail hr)).span
  have hRef : LinBig B S (fun q =>
      NativeShape.wordEnvelope (q.x.work T).arrays (q.x.nodes T) T.port q.x.suffix T.degree
        (Fintype.card D) T.resolution T.power
        ((T.grid.fieldFactor + 1) ^ (T.degrees.tail.length + 1) *
          (q.x.cursor.widthBound + 1))) := by
    change LinBig B S (fun q => [q.x.frontier T, 1, 2 ^ T.port, 2 ^ q.x.suffix, T.degree,
      2 ^ T.port * T.degree, 2 ^ T.port * Fintype.card D, T.power, T.power * T.resolution,
      (T.grid.fieldFactor + 1) ^ (T.degrees.tail.length + 1) *
        (q.x.cursor.widthBound + 1) + 1].sum)
    simp only [List.sum_cons, List.sum_nil]
    lin_arith
  have hStage : LinBig B S (fun q => Capacity.largest (Capacity.stage T i t q.x)) := by
    apply LinCols.largest
    have hcb := hc.base
    dsimp only [Capacity.stage]
    lin_arith
  have hMid : PolyBounded S (fun q => middleBound T q.x) := by
    dsimp only [middleBound]; small_arith
  have hScan : LinBig B S (fun q => Capacity.largest (scanBounds T q.x)) := by
    apply LinCols.largest
    have hArenaEnd : LinBig B S (fun q => (q.x.arena T).routes + (q.x.arena T).count) :=
      hfront.of_le fun q => Capacity.arenaEnd_le_frontier T q.x
    have hReg : LinBig B S (fun q => q.x.nodes T * 2 ^ q.x.suffix) :=
      LinBig.mul_small_left hnodes hspan
    have hDem : LinBig B S (fun q =>
        refreshDemands (q.x.arena T) (q.x.nodes T) q.x.suffix) := by
      dsimp only [refreshDemands, refreshCopies, refreshArrays]
      have hPort := (LinDim.add T.port hr).span
      have hArR : LinBig B S (fun q => (q.x.arena T).routes) :=
        hArenaEnd.of_le fun _ => Nat.le_add_right ..
      have hArC : LinBig B S (fun q => (q.x.arena T).count) :=
        hArenaEnd.of_le fun _ => Nat.le_add_left ..
      lin_arith
    dsimp only [scanBounds, sq]
    lin_arith
  have hAll : LinBig B S (fun q => Capacity.largest (frameBounds T i t q.x)) := by
    apply LinCols.largest
    dsimp only [frameBounds]
    lin_arith
  exact hAll

private structure RowBoundIn {K D : Type} [Fintype D] (T : BlockTables K D)
    (i t : Params) (link : Bool) where
  st : Visit.State
  b : ℕ
  s : ℕ
  limits : FrameLimits T (Visit.current T link st) b s
  hNextN : Visit.nextNodes T link st ≤ s
  hNextSuf : Visit.nextSuffix T link st ≤ s
  hInputs : Capacity.largest (Visit.inputs st) ≤ b
  hSucc : Capacity.largest (Visit.inputs (phaseNext T i t link st)) ≤ b
  hNextSpan : 2 ^ Visit.nextSuffix T link st ≤ b

private theorem rowBound_linBig {K D : Type} [Fintype D] (T : BlockTables K D)
    (i t : Params) (link : Bool) :
    ∃ C e : ℕ, ∀ q : RowBoundIn T i t link,
      rowBound T i t link q.st ≤ C * (q.b + 1) * (q.s + 1) ^ e := by
  let B : RowBoundIn T i t link → ℕ := fun q => q.b
  let S : RowBoundIn T i t link → ℕ := fun q => q.s
  let f : RowBoundIn T i t link → FrameLayout := fun q => Visit.current T link q.st
  obtain ⟨hn, hr, hc, hshapes, hraw, hfront⟩ :=
    lin_frame T B S f RowBoundIn.limits
  have hroutes : LinBig B S (fun q => ((f q).work T).arrays.routes.route) :=
    hfront.of_le fun _ => Nat.le_add_right ..
  have hCore := lin_decision_bank T i t hn hr hraw hshapes hc
  have hBank : LinCols B S (fun q => visitWords T i t link q.st) := by
    cases link with
    | false =>
      simp only [visitWords, f, Visit.current, Bool.false_eq_true, ↓reduceIte, rowState,
        NativeOrdered.banks] at hCore ⊢
      exact LinCols.append hCore (LinCols.constant _)
    | true =>
      have hNextN : PolyBounded S (fun q => Visit.nextNodes T true q.st) :=
        .of_le fun q => q.hNextN
      have hNextD : LinDim B S (fun q => Visit.nextSuffix T true q.st) :=
        ⟨.of_le fun q => q.hNextSuf, .input fun q => q.hNextSpan⟩
      have hLabels := lin_label_bank (T.degrees.headD T.port) hNextN
        (lin_lanes T.port T.degrees.tail hNextD) hroutes hfront
      simp only [visitWords, f, Visit.current, Visit.nextNodes, Visit.nextSuffix, ↓reduceIte,
        rowState, NativeOrdered.banks, Visit.layout] at hCore hLabels ⊢
      exact LinCols.append hCore hLabels
  have hWords : LinBig B S (fun q => Capacity.largest (visitWords T i t link q.st)) :=
    LinCols.largest hBank
  have hStart : LinBig B S (fun q => Capacity.largest (Visit.inputs q.st)) :=
    .input fun q => q.hInputs
  have hSucc : LinBig B S (fun q => Capacity.largest (Visit.inputs (phaseNext T i t link q.st))) :=
    .input fun q => q.hSucc
  have hAddr : LinBig B S (fun q => q.st.address) :=
    hStart.of_le fun q => Finset.le_sup (f := Visit.inputs q.st) (Finset.mem_univ (12 : Fin 14))
  change LinBig B S (fun q => Capacity.largest (Visit.inputs q.st) +
    Capacity.largest (Visit.inputs (phaseNext T i t link q.st)) +
    Capacity.largest (visitWords T i t link q.st) + (q.st.address + rowSize T i t) + 1)
  lin_arith

private theorem tableBound_le_of_frames {K D : Type} [Fintype D] (T : BlockTables K D)
    (i t : Params) (r shapes d n : ℕ) (c : Cursor) (raw b : ℕ)
    (hF : ∀ x ∈ publicLayouts T r shapes d n c raw,
      Capacity.largest (frameBounds T i t x) ≤ b) :
    tableBound T i t r shapes d n c raw ≤ b := by
  induction d generalizing n c raw with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    exact max_le (hF _ List.mem_cons_self)
      (ih _ _ _ fun x hx => hF x (List.mem_cons_of_mem _ hx))

private theorem rowPeak_le_of_bound {K D : Type} [Fintype D] (T : BlockTables K D)
    {i t : Params} {g Smax : ℕ} (bound : ℕ → ℕ → ℕ)
    (hFit : ∀ link (q : RowBoundIn T i t link), rowBound T i t link q.st ≤ bound q.b q.s)
    (st : Visit.State) (k : ℕ) (hk : k ≤ g)
    (hSpace : st.address + rowSize T i t * (k + 1) ≤ g)
    (hSmall : ∀ x ∈ publicLayouts T st.suffix st.shapes (k + 1) st.n st.cursor st.raw,
      FrameLimits T x g Smax) :
    rowPeak T i t k st ≤ bound g Smax := by
  have hStateWords : ∀ (u : Visit.State) (m : ℕ),
      let x := Visit.layout T u m
      FrameLimits T x g Smax → u.remaining ≤ g → u.address ≤ g →
      Capacity.largest (Visit.inputs u) ≤ g := by
    intro u m x hx hRem hAddr
    refine Finset.sup_le fun j _ => ?_
    have hIn : ∀ a : Fin 11, LayoutForms.inputs x a ≤ g := fun a =>
      ((Finset.le_sup (f := LayoutForms.inputs x) (Finset.mem_univ a)).trans
        (le_max_left ..)).trans hx.registers
    have hSufLe : u.suffix ≤ x.suffix := by
      change u.suffix ≤ T.inputLanes u.suffix m
      rw [T.inputLanes_eq]; omega
    fin_cases j
    · exact hIn 0
    · exact hRem
    · exact hIn 2
    · exact hIn 3
    · exact hIn 4
    · exact hIn 5
    · exact hIn 6
    · exact hIn 7
    · exact hIn 8
    · exact hIn 9
    · exact hIn 10
    · exact hx.raw
    · exact hAddr
    · exact hSufLe.trans (hIn 1)
  induction k generalizing st with
  | zero =>
    have hx := hSmall _ List.mem_cons_self
    have hAddr : st.address ≤ g := (Nat.le_add_right ..).trans hSpace
    have hOne : 1 ≤ g := (Nat.two_pow_pos _).trans_le ((le_max_right ..).trans hx.registers)
    have hSW := hStateWords (Visit.Control.counted st 0) 0 hx (Nat.zero_le _) hAddr
    exact hFit false ⟨Visit.Control.counted st 0, g, Smax, hx, Nat.zero_le _, Nat.zero_le _,
      hSW, hSW, hOne⟩
  | succ k ih =>
    let a := Visit.Control.counted st k
    let u := advanceRow T i t a
    have hx := hSmall _ List.mem_cons_self
    have hTail : ∀ y ∈ publicLayouts T u.suffix u.shapes (k + 1) u.n u.cursor u.raw,
        FrameLimits T y g Smax :=
      fun y hy => hSmall y (List.mem_cons_of_mem _ hy)
    have hNext := hTail _ List.mem_cons_self
    have hAfter : u.address + rowSize T i t * (k + 1) ≤ g := by
      change st.address + rowSize T i t + rowSize T i t * (k + 1) ≤ g
      rw [Nat.add_right_comm, Nat.add_assoc]
      rwa [Nat.mul_succ (rowSize T i t) (k + 1)] at hSpace
    have hAdr : u.address ≤ g := (Nat.le_add_right ..).trans hAfter
    have hk' : k ≤ g := (Nat.le_succ k).trans hk
    have hAddrA : a.address ≤ g := (Nat.le_add_right ..).trans hSpace
    have hSWa := hStateWords a (k + 1) hx hk' hAddrA
    have hSWu := hStateWords u k hNext hk' hAdr
    have hStep := hFit true ⟨a, g, Smax, hx, hNext.nodes, hNext.suffix, hSWa, hSWu,
      (le_max_right ..).trans hNext.registers⟩
    exact max_le hStep (ih u hk' hAfter hTail)

/-- Address, clock and stage bounds for admission at one layout. -/
@[expose] def DiagonalAdmissionAt {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (i t : Params) (extra per C e workBase r k W : ℕ) : Prop :=
    let d := k + 1
    let h := T.inputLanes r d
    let V := h * 2 ^ h
    let B := workBase + V * (stageBits T W + growthBits T + 1)
    let S := h + d + Capacity.width T d W + T.outputBases d h + 2
    shiftedBound T i t extra workBase r k W ≤ C * (B + 1) * (S + 1) ^ e ∧
    decisionClock T i t per workBase r k W ≤ V * DecisionRoot.ticksPerPosition T i t per W ∧
    ((shiftedLayoutStages T i t workBase r k W).map Prod.snd).sum ≤ C * (V + 1) ∧
    ∀ p ∈ shiftedLayoutStages T i t workBase r k W,
      p.1 + 8 * p.2 ≤ C * (B + 1) * (S + 1) ^ e ∧
      p.2 * (41 * (shiftedMaxWidth T i t workBase r k W) ^ 2) ≤ C * (B + 1) * (S + 1) ^ e

/-- Uniform estimates for the decision subroutine at every starting address. -/
abbrev DiagonalAdmission {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (i t : Params) (extra per C e : ℕ) : Prop :=
  ∀ workBase r k W, DiagonalAdmissionAt T i t extra per C e workBase r k W

/-- **Master linear-in-volume bound for shifted `AdmissionAndDirectory`**: separating the large
volume/address scale `B = workBase + V * (stageBits + growthBits + 1)` from the small scale
`S = h + d + width + outputBases + 2`, every word in `shiftedBound` and every stage in
`shiftedLayoutStages` is linear in `B` (times `poly(S)`), while `decisionClock` is linear in `V`
times `ticksPerPosition`. -/
theorem exists_shiftedAdmission_bounds {K D : Type} [Field K] [Fintype D] [DecidableEq D]
    (T : BlockTables K D) (v : T.Valid) (i t : Params) (extra per : ℕ) :
    ∃ C e : ℕ, DiagonalAdmission T i t extra per C e := by
  let d (p : ShiftIn) := p.k + 1
  let h (p : ShiftIn) := T.inputLanes p.suffix (d p)
  let V (p : ShiftIn) := h p * 2 ^ h p
  let B (p : ShiftIn) := p.workBase + V p * (stageBits T p.port + growthBits T + 1)
  let S (p : ShiftIn) := h p + d p + Capacity.width T (d p) p.port + T.outputBases (d p) (h p) + 2
  let s (p : ShiftIn) := shiftedState T i t p.workBase p.suffix (d p) p.port
  let j := T.degrees.headD T.port
  have hPos (p : ShiftIn) : 0 < h p :=
    Nat.zero_lt_two.trans_le (T.inputLanes_two_le v p.suffix (d p) (Nat.zero_lt_succ p.k))
  have hB_self : LinBig B S B := .input fun _ => le_rfl
  have hH : PolyBounded S h := .of_le fun p => by dsimp only [S]; omega
  have hD : PolyBounded S d := .of_le fun p => by dsimp only [S]; omega
  have hK : PolyBounded S (fun p => p.k) := hD.mono fun p => by dsimp only [d]; omega
  have hSuf : PolyBounded S (fun p => p.suffix) := hH.mono fun p => by
    change p.suffix ≤ T.inputLanes p.suffix (d p); rw [T.inputLanes_eq]; omega
  have hW : PolyBounded S (fun p => p.port) := .of_le fun p => by
    have hw : p.port ≤ Capacity.width T (d p) p.port :=
      (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _))
    dsimp only [S]; omega
  have hFields : PolyBounded S (fun p => Capacity.width T (d p) p.port) :=
    .of_le fun p => by dsimp only [S]; omega
  have hOutB : PolyBounded S (fun p => T.outputBases (d p) (h p)) :=
    .of_le fun p => by dsimp only [S]; omega
  have hWB_in : LinBig B S (fun p => p.workBase) := LinBig.input fun _ => Nat.le_add_right ..
  have hVol : LinBig B S V := LinBig.input fun _ =>
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_left ..)
  have hLanes : LinBig B S (fun p => 2 ^ h p) :=
    hVol.of_le fun p => Nat.le_mul_of_pos_left _ (hPos p)
  have hCharge : LinBig B S (fun p => guessBitCharge T p.suffix (d p) (h p) p.port) := by
    have hBound : LinBig B S (fun p => 2 * (guessUnit T + indexUnit T) * B p) := by lin_arith
    refine hBound.of_le fun p => (guessBitCharge_le T v p.suffix (d p) (h p) p.port).trans ?_
    rw [Nat.mul_comm (h p * 2 ^ h p), Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.le_add_left ..))
  have hSrc : LinBig B S (fun p => shiftedSource p.workBase (d p)) := by
    dsimp only [shiftedSource, DecisionRoot.source]; lin_arith
  have hBase : LinBig B S (fun p => (s p).address) := hSrc.add hCharge
  have hGuesses : LinBig B S (fun p => (s p).cursor.guesses) := by
    change LinBig B S (fun p => (s p).address + rowSize T i t * d p); lin_arith
  have hShapes : LinBig B S (fun p => (s p).shapes) := by
    have hBound : LinBig B S (fun p => (s p).cursor.guesses + V p * (2 * selectionUnit T i t)) := by
      lin_arith
    refine hBound.of_le fun p => ?_
    have endAt := inputEnd_le T v i t 0 p.suffix (d p) (h p) (hPos p)
    change 0 + _ * _ + guessSize T p.suffix (d p) (h p) + indexSize T p.suffix (d p) (h p) ≤
      0 + V p * (2 * selectionUnit T i t) at endAt
    change (s p).cursor.guesses + guessSize T p.suffix (d p) (h p) +
      indexSize T p.suffix (d p) (h p) ≤ _
    omega
  have hRaw : LinBig B S (fun p => (s p).raw) := hShapes.of_le fun _ => Nat.le_add_right ..
  have hCB : LinBig B S (fun p => (s p).cursor.base) := by
    have hEq : (fun p : ShiftIn => (s p).cursor.base) = fun p =>
        (rootBase (h p) (2 ^ j) (DecisionRoot.widthBase T.grid (s p).shapes) +
          h p * 2 ^ j + h p * 2 ^ j + h p * 2 ^ j) + 2 * (h p * 2 ^ j) + h p + h p +
          ForbiddenRows.length (2 ^ j) := by
      funext p
      rfl
    rw [hEq]
    dsimp only [rootBase, DecisionRoot.widthBase]
    lin_arith
  let vs (p : ShiftIn) := Capacity.visitScale T p.suffix (d p) (h p) (s p).cursor
  have hsN : PolyBounded S (fun p => (s p).n) := hH
  have hsRem : PolyBounded S (fun p => (s p).remaining) := hD
  have hsSuf : PolyBounded S (fun p => (s p).suffix) := hSuf
  have hsWB : PolyBounded S (fun p => (s p).cursor.widthBound) := hW
  have hFieldsS : PolyBounded S (fun p => Capacity.width T (d p) (s p).cursor.widthBound) := hFields
  have hVS : LinBig B S vs := by
    have hVeq : LinBig B S (fun p => h p * 2 ^ T.inputLanes p.suffix (d p)) := hVol
    dsimp only [vs, Capacity.visitScale]; lin_arith
  have hAlloc (p : ShiftIn) : Capacity.CursorAllocated (s p).cursor :=
    Capacity.entry_allocated _ _ _ _ _ _ ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have hLow (p : ShiftIn) : (s p).shapes ≤ (s p).cursor.base :=
    DecisionRoot.shapes_le_cursor T.grid _ _ _ _ _
  have hSafeG (p : ShiftIn) : (s p).cursor.guesses + guessSize T p.suffix (d p) (h p) ≤
      (s p).cursor.base := (Nat.le_add_right ..).trans (hLow p)
  have hSafeR (p : ShiftIn) : (s p).raw + indexSize T p.suffix (d p) (h p) ≤
      (s p).cursor.base := hLow p
  -- Both the frame evaluator and the row writer use the same layout estimates.
  let frame (p : ShiftIn) (x : FrameLayout)
      (hx : x ∈ publicLayouts T p.suffix (s p).shapes (d p) (h p) (s p).cursor (s p).raw) :
      FrameBoundIn T := by
    have hAl := Capacity.layout_allocated T p.suffix (s p).shapes (d p) (h p) (s p).cursor
      (s p).raw (hAlloc p) (hPos p) x hx
    have hReg := Capacity.registerScale_le T v p.suffix (s p).shapes (d p) (h p) (s p).cursor
      (s p).raw (hAlloc p) (hPos p) (hLow p) (hSafeG p) x hx
    have hNx : (x.nextCursor T (T.nextBases x.n)).base ≤ vs p :=
      ((Visit.Address.schedule_le T v p.suffix (s p).shapes (d p) (h p) (s p).cursor
        (s p).raw (hPos p) x hx).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
    have hRanges := Visit.Address.layout_ranges T v p.suffix (s p).shapes (d p) (h p)
      (s p).cursor (s p).raw x hx
    have hBaseVS : (s p).cursor.base ≤ vs p :=
      ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
    have hRawVS : x.raw ≤ vs p :=
      (Nat.le_add_right x.raw (x.indexWords T)).trans (hRanges.2.2.2.2.1.trans
        ((hSafeR p).trans hBaseVS))
    have hWB := Capacity.widths_le T p.suffix (s p).shapes (d p) (h p) (s p).cursor (s p).raw x hx
    have hFG : 0 < T.fieldGrowth :=
      Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.succ_pos _) _)
    have hXwb : x.cursor.widthBound ≤ Capacity.width T (d p) p.port :=
      (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ hFG).trans hWB)
    have hXn := publicLayouts_n_le T p.suffix (s p).shapes (d p) (h p) (s p).cursor (s p).raw x hx
    have hXsuf : x.suffix ≤ h p := publicLayouts_suffix_le T p.suffix (s p).shapes (d p) (h p)
      (s p).cursor (s p).raw x hx
    refine ⟨x, vs p, S p, hAl.2.2, ⟨?_, ?_, ?_, hReg, hNx, hRawVS⟩⟩ <;>
      dsimp only [S] <;> omega
  have hTables : LinBig B S (fun p =>
      tableBound T i t p.suffix (s p).shapes (d p) (h p) (s p).cursor (s p).raw) := by
    obtain ⟨C, e, hC⟩ := frameBounds_linBig T i t
    have hBound : LinBig B S (fun p => C * (vs p + 1) * (S p + 1) ^ e) := by lin_arith
    exact hBound.of_le fun p =>
      tableBound_le_of_frames T i t _ _ _ _ _ _ _ fun x hx => hC (frame p x hx)
  -- Take the maximum over the two possible row types before composing their bounds.
  let gScale (p : ShiftIn) := vs p + (s p).address + rowSize T i t * d p + d p
  have hGScale : LinBig B S gScale := by dsimp only [gScale]; lin_arith
  have hRows : LinBig B S (fun p => writerCapacity T i t (s p)) := by
    obtain ⟨Cf, ef, hf⟩ := rowBound_linBig T i t false
    obtain ⟨Ct, et, ht⟩ := rowBound_linBig T i t true
    have hFalse : LinBig B S (fun p => Cf * (gScale p + 1) * (S p + 1) ^ ef) := by lin_arith
    have hTrue : LinBig B S (fun p => Ct * (gScale p + 1) * (S p + 1) ^ et) := by lin_arith
    refine (LinBig.of_small hK).max ((hFalse.max hTrue).of_le
      (f := fun p => rowPeak T i t p.k (s p)) fun p => ?_)
    apply rowPeak_le_of_bound T (g := gScale p) (Smax := S p)
      (fun b s => max (Cf * (b + 1) * (s + 1) ^ ef) (Ct * (b + 1) * (s + 1) ^ et))
    · intro link q
      cases link with
      | false => exact (hf q).trans (le_max_left ..)
      | true => exact (ht q).trans (le_max_right ..)
    · dsimp only [gScale, d]; omega
    · dsimp only [gScale, d]; omega
    · intro x hx
      exact (frame p x hx).limits.mono (show vs p ≤ gScale p by dsimp only [gScale]; omega)
  -- Initial register banks of `rootState`, `prepareState`, `decisionState`
  have hInBank : LinCols B S (fun p => Visit.inputs (s p)) := by
    have cw := hCB.of_le fun p => (hAlloc p).widths
    have cc := hCB.of_le fun p => (hAlloc p).colors
    have co := hCB.of_le fun p => (hAlloc p).offsets
    have ct := hCB.of_le fun p => (hAlloc p).targets
    have cs := hCB.of_le fun p => (hAlloc p).shifts
    dsimp only [Visit.inputs]
    lin_arith
  have hPrep : LinBig B S (fun p =>
      Capacity.largest (prepareState T extra (s p) p.port p.workBase
        (shiftedSource p.workBase (d p)) (fun _ => 0)).regs) := by
    apply LinCols.largest
    have hVeq : LinBig B S (fun p => (s p).n * 2 ^ T.inputLanes (s p).suffix (s p).remaining) :=
      hVol
    dsimp only [prepareState, packingState, PackingRows.initial, PackingRows.controls,
      PackingRow.initial, writerRegs, NativeOrdered.banks]
    lin_arith
  have hDecide : LinBig B S (fun p =>
      Capacity.largest (decisionState T i t (s p) p.workBase (fun _ => 0)).regs) := by
    apply LinCols.largest
    dsimp only [decisionState, NativeOrdered.banks, Loop.initial, DecisionLoop.initial]
    lin_arith
  have hRoot : LinBig B S (fun p =>
      Capacity.largest (DecisionRoot.rootState T (s p) p.k p.port (fun _ => 0)).regs) := by
    have hRegB : LinBig B S (fun p =>
        Startup.registerBound (h p) j p.port
          (DecisionRoot.widthBase T.grid (s p).shapes)) := by
      dsimp only [Startup.registerBound, rootBase, DecisionRoot.widthBase]
      lin_arith
    have hHigh : LinCols B S (fun p =>
        (rootInitial (h p) j
          (laneBits T.port (T.inputLanes p.suffix p.k) T.degrees.tail) p.port
          (DecisionRoot.widthBase T.grid (s p).shapes) (fun _ => 0)).regs) := fun a =>
      hRegB.of_le fun p => Startup.rootRegs_le _ _ _ _ _ _ (by
        change _ = laneBits T.port (T.inputLanes p.suffix p.k) T.degrees
        conv_rhs => rw [degrees_cons v]
        rfl) a
    apply LinCols.largest
    change LinCols B S (fun p => Fin.append (![(s p).shapes, 0, 1] : Fin 3 → ℕ) _)
    apply LinCols.append _ hHigh
    lin_arith
  have hShifted : LinBig B S (fun p =>
      shiftedBound T i t extra p.workBase p.suffix p.k p.port) := by
    unfold shiftedBound
    apply LinCols.largest
    exact LinCols.cons (LinBig.literal _) (LinCols.cons (LinBig.literal _)
      (LinCols.cons hLanes (LinCols.cons (LinBig.literal _) (LinCols.cons hCB
        (LinCols.cons hRows (LinCols.cons hTables (LinCols.cons hRoot
          (LinCols.cons hPrep (LinCols.cons hDecide (LinCols.constant _))))))))))
  have hStageProd : LinBig B S (fun p =>
      (V p * blockMotifUnit T.port T.degrees) * (41 * Capacity.width T (d p) p.port ^ 2)) := by
    lin_arith
  have hMaster : LinBig B S (fun p =>
      max (shiftedBound T i t extra p.workBase p.suffix p.k p.port)
        (max (vs p)
          ((V p * blockMotifUnit T.port T.degrees) *
            (41 * Capacity.width T (d p) p.port ^ 2)))) :=
    hShifted.max (hVS.max hStageProd)
  obtain ⟨C0, e0, hC0⟩ := hMaster
  refine ⟨max C0 (blockMotifUnit T.port T.degrees), e0, fun workBase r k W => ?_⟩
  let p : ShiftIn := ⟨workBase, r, k, W⟩
  have hM := hC0 p
  have hC0_le : C0 * (B p + 1) * (S p + 1) ^ e0 ≤
      max C0 (blockMotifUnit T.port T.degrees) * (B p + 1) * (S p + 1) ^ e0 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left ..))
  have hMaxW : shiftedMaxWidth T i t workBase r k W ≤ Capacity.width T (d p) W :=
    iterationMaxWidth_le T r (s p).shapes (d p) (h p) (s p).cursor (s p).raw
  have hSumM : ((shiftedLayoutStages T i t workBase r k W).map Prod.snd).sum ≤
      V p * blockMotifUnit T.port T.degrees :=
    iterationLayoutStages_motifs_sum_le T v r (s p).shapes (d p) (h p) (s p).cursor (s p).raw
  refine ⟨(le_max_left ..).trans (hM.trans hC0_le),
    shifted_decisionClock_le T v i t per workBase r k W, ?_, ?_⟩
  · calc ((shiftedLayoutStages T i t workBase r k W).map Prod.snd).sum
        ≤ V p * blockMotifUnit T.port T.degrees := hSumM
      _ = blockMotifUnit T.port T.degrees * V p := Nat.mul_comm ..
      _ ≤ max C0 (blockMotifUnit T.port T.degrees) * (V p + 1) :=
          Nat.mul_le_mul (le_max_right ..) (Nat.le_succ _)
  · intro st hst
    constructor
    · have hEnd := iterationLayoutStages_end_le T v r (s p).shapes (d p) (h p) (s p).cursor
        (s p).raw (hPos p) st hst
      exact hEnd.trans (((le_max_left ..).trans (le_max_right ..)).trans (hM.trans hC0_le))
    · have hMem : st.2 ≤ ((shiftedLayoutStages T i t workBase r k W).map Prod.snd).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hst)
      calc st.2 * (41 * shiftedMaxWidth T i t workBase r k W ^ 2)
          ≤ (V p * blockMotifUnit T.port T.degrees) *
              (41 * Capacity.width T (d p) W ^ 2) :=
            Nat.mul_le_mul (hMem.trans hSumM)
              (Nat.mul_le_mul_left 41 (Nat.pow_le_pow_left hMaxW 2))
        _ ≤ _ := ((le_max_right ..).trans (le_max_right ..)).trans (hM.trans hC0_le)

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
