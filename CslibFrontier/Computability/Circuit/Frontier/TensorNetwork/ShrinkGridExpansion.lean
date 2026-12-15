/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkPhysicalExpansion

/-!
# A fixed six-party grid expands the physical shrinking wire tensor

Choose the grid, table entries and energy test once. Each CD occurrence contributes
one bounded payload vector passing that test. The outer sum selects a vector for
every actual CD arc. Each joint term contracts exactly the regularized physical slots
in the layout determined by the selected widths.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open Geometry SixPartyLayout PortRefresh Finset

/-- One announced payload in the public rectangle, passing the rational energy test. -/
abbrev AdmittedPayload (old : Demand → ℕ) (rate : ℚ) (A u n bound : ℕ) :=
  {v : PayloadVector u bound // admitsWidths rate A old (fun e => u * n + (v e).val)}

/-- Physical width of an admitted motif wire, including its selector bits. -/
def AdmittedPayload.width {old rate A u n bound} (v : AdmittedPayload old rate A u n bound)
    (e : Supply) := u * n + (v.val e).val

/-- The fixed grid of shapes and table entries used at all old widths. -/
structure ShrinkGrid (K : Type) where
  /-- Resolution of the public direction grid. -/
  resolution : ℕ
  /-- Common base power and selector width. -/
  power : ℕ
  /-- Base table dimensions for each direction. -/
  shape : (Demand → Fin (resolution + 1)) → BaseShape
  /-- Scalar entries of all fixed base tables. -/
  scalar (z : Demand → Fin (resolution + 1)) :
    EntryIndex (shape z).width (fun e => power * (z e).val) → K
  /-- Rational slope for admitting payloads. -/
  rate : ℚ
  /-- Additive allowance for one occurrence. -/
  allowance : ℕ

namespace ShrinkGrid

variable {K : Type} [Field K] (S : ShrinkGrid K)
    {X T L : Type} [AddGroup T] {d : ℕ} {G : Geometry X T L d}

open scoped Classical in
/-- The physical expansion for one geometry and arbitrary widths. The direction and
fit of each actual demand are chosen before any exterior fields are supplied. -/
def Expands [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]
    (O : G.BundleOrder) (w : Dart X T L d → ℕ) (hd : 0 < d) : Prop :=
  let old := O.demandAt w
  let u (m : G.Motif) := gridCopies (old m) S.resolution S.power
  ∃ z : G.Motif → Demand → Fin (S.resolution + 1),
    (∀ m e, (z m e).val = gridDirection (old m) S.resolution S.power e) ∧
    (∀ m p, targetWidth (old m) p ≤ ∑ _ : Fin (u m),
        targetWidth (fun e => S.power * (z m e).val) p) ∧
    let I (m : G.Motif) := AdmittedPayload (old m) S.rate S.allowance (u m) S.power
      (S.shape (z m)).bound
    ∀ src dst out (next : Equiv.Perm T)
      (pos : ∀ e, 0 < slotCount (2 ^ (2 * d + 1) * d) d out e),
      (∏ e, tie (R := K) (src e) (G.move.symm_apply_apply e ▸ dst (G.move e))) =
        ∑ k : (m : G.Motif) → I m,
          let widths (m : G.Motif) := (k m).width
          let first := cheaperLayout widths
          let h : ∀ e : Shared first, 0 < keptCount d out first e := fun e => by
            simpa [keptCount, e.property] using pos e.val
          let F (m : G.Motif) := packedLocalMap (s := S.power) (S.shape (z m)).width
            (fun e => S.power * (z m e).val) (fun e => ((k m).val e).val) (S.scalar (z m))
            (targetSlices (u := u m) (old m) _ (O.fieldsAt w hd src dst m))
          ∑ bits : (a : G.PaddedSlot first out) → BitString (G.paddedWidth widths a),
            ∏ v, G.localTable widths h next F v (fun a => bits a.val)

/-- Run the same fixed grid over coefficients realizing its integer base equations. -/
def withScalars {R : Type} (a : (z : Demand → Fin (S.resolution + 1)) →
    EntryIndex (S.shape z).width (fun e => S.power * (z e).val) → R) : ShrinkGrid R :=
  ⟨S.resolution, S.power, S.shape, a, S.rate, S.allowance⟩

/-- The actual coefficients satisfy every integral base-table identity. -/
def Solves {R : Type} [CommRing R] (a : (z : Demand → Fin (S.resolution + 1)) →
    EntryIndex (S.shape z).width (fun e => S.power * (z e).val) → R) : Prop :=
  ∀ z x, MvPolynomial.eval₂ (Int.castRingHom R) (a z)
    ((S.shape z).equation (fun e => S.power * (z e).val) x) = 0

/-- One grid provides physical expansions for all old geometries and widths. -/
def ExpandsAll : Prop :=
  ∀ {X T L : Type} [AddGroup T] [Fintype X] [Fintype T] [Fintype L]
    [DecidableEq X] [DecidableEq T] [DecidableEq L] {d : ℕ} {G : Geometry X T L d}
    (O : G.BundleOrder) (w : Dart X T L d → ℕ) (hd : 0 < d), S.Expands O w hd

/-- The resolution, power, shapes, slope and additive allowance can be fixed before
a second field is chosen. Any solution of the same equations in that field supplies
the full physical expansions there without a new choice of grid or slope. -/
theorem exists_portable (K : Type) [Field K] {H : ℝ} (hH : 31 / 16 < H) :
    ∃ S : ShrinkGrid K, 0 < S.resolution ∧ 0 < S.power ∧ (31 / 16 : ℝ) < S.rate ∧
      (S.rate : ℝ) < H ∧ (∀ z, (S.shape z).count ≤ 2 ^ S.power) ∧ S.Solves S.scalar ∧
      ∀ (R : Type) [Field R] (a : (z : Demand → Fin (S.resolution + 1)) →
        EntryIndex (S.shape z).width (fun e => S.power * (z e).val) → R),
        S.Solves a → (S.withScalars a).ExpandsAll := by
  classical
  obtain ⟨B, n, shape, rate, A, hB, hn, hr, hR, base, convertAll⟩ :=
    exists_uniform_grouped_conversion K hH
  choose scalar hscalar using fun z => (base z).2
  let S : ShrinkGrid K := ⟨B, n, shape, scalar, rate, A⟩
  refine ⟨S, hB, hn, hr, hR, fun z => (base z).1, hscalar, ?_⟩
  intro R _ coeff solve X T L _ _ _ _ _ _ _ d G O w hd
  let old := O.demandAt w
  let u (m : G.Motif) := gridCopies (old m) B n
  choose z hz fits convert using fun m : G.Motif => convertAll (old m)
  refine ⟨z, hz, ?_, ?_⟩
  · intro m p
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    cases p <;> first | exact fits m .ab | exact fits m .cd | exact Nat.zero_le _
  dsimp only
  intro src dst out next pos
  let I (m : G.Motif) := AdmittedPayload (old m) rate A (u m) n (shape (z m)).bound
  let table (m : G.Motif) (v : PayloadVector (u m) (shape (z m)).bound) :=
    packedLocalMap (s := n) (shape (z m)).width (fun e => n * (z m e).val)
      (fun e => (v e).val) (coeff (z m))
      (targetSlices (u := u m) (old m) _ (O.fieldsAt w hd src dst m))
  apply O.expand_wires w hd out next pos src dst I (fun _ k => k.width) (fun m k => table m k.val)
  intro m
  rw [convert m R (coeff (z m)) (solve (z m)) _ (fun _ => true)]
  simp_rw [← contract_eq_absorb]
  exact sum_subtype _ (fun _ => by simp [u]) (fun v => contract _ (table m v))

open scoped Classical in
/-- For any field, the fixed grid supplies all one-motif identities and therefore
the entire expansion on actual slots. Its admission slope can be any distance above
31/16. All shapes and entries are fixed before the geometry and old wire widths. -/
theorem exists_expanding (K : Type) [Field K] {H : ℝ} (hH : 31 / 16 < H) :
    ∃ S : ShrinkGrid K, 0 < S.resolution ∧ 0 < S.power ∧ (31 / 16 : ℝ) < S.rate ∧
      (S.rate : ℝ) < H ∧ (∀ z, (S.shape z).count ≤ 2 ^ S.power ∧ ∀ x,
        MvPolynomial.eval₂ (Int.castRingHom K) (S.scalar z)
          ((S.shape z).equation (fun e => S.power * (z e).val) x) = 0) ∧
      ∀ {X T L : Type} [AddGroup T] [Fintype X] [Fintype T] [Fintype L]
        [DecidableEq X] [DecidableEq T] [DecidableEq L] {d : ℕ} {G : Geometry X T L d}
        (O : G.BundleOrder) (w : Dart X T L d → ℕ) (hd : 0 < d), S.Expands O w hd := by
  obtain ⟨S, hB, hn, hr, hR, hc, hs, h⟩ := exists_portable K hH
  refine ⟨S, hB, hn, hr, hR, fun z => ⟨hc z, hs z⟩, ?_⟩
  exact h K S.scalar hs

end ShrinkGrid

end Cslib.Circuits.Frontier.ShrinkPacking
