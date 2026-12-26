/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.WangTile.Robinson.Canonical.Patches
import CslibFrontier.Computability.WangTile.Robinson.Forcing
import CslibFrontier.Computability.WangTile.Robinson.FreeGrid.Obstruction
import CslibFrontier.Computability.WangTile.Robinson.Hierarchy
import CslibFrontier.Computability.WangTile.Robinson.Realization
import CslibFrontier.Computability.WangTile.Robinson.Recognizability
import CslibFrontier.Computability.WangTile.Robinson.RedPaths.Certificates
import CslibFrontier.Computability.WangTile.Robinson.Shading.Geometry
import Mathlib.Data.Fin.VecNotation

/-!
# Robinson hierarchy, shading, canonical patches, free-grid forcing, and realization tests

Concrete patch witnesses for Robinson recognizability, quarter-subdivision red paths and board
shading geometry, canonical patch routing roles and coarsening, free-grid forcing/refutations,
and pointed-payload realization.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.WangTileRobinson

open Cslib Cslib.WangTile Cslib.WangTile.Robinson

/-! ### Robinson hierarchy and recognizability -/

private def neighborhood : Neighborhood where
  cell i j := (![![6, 67, 7, 66], ![20, 40, 28, 40],
    ![4, 64, 5, 62], ![15, 3, 18, 89]] : Fin 4 → Fin 4 → Index) j i
  horizontal := by decide
  vertical := by decide
  phase := by decide

/-- Recognizability holds on `neighborhood`; an isolated matching 2×2 block has no parent. -/
example :
    (∃! p : Index,
      childBlock p 0 0 = 40 ∧ childBlock p 1 0 = 28 ∧
        childBlock p 0 1 = 64 ∧ childBlock p 1 1 = 5) ∧
    childBlock 16 0 0 = 40 ∧ childBlock 16 1 0 = 28 ∧
    childBlock 16 0 1 = 64 ∧ childBlock 16 1 1 = 5 ∧
    (components 33).thin = .a ∧
    (tile (components 33)).right = (tile (components 14)).left ∧
    (tile (components 77)).right = (tile (components 6)).left ∧
    (tile (components 33)).top = (tile (components 77)).bottom ∧
    (tile (components 14)).top = (tile (components 6)).bottom ∧
    (¬ ∃ p : Index,
      childBlock p 0 0 = 33 ∧ childBlock p 1 0 = 14 ∧
        childBlock p 0 1 = 77 ∧ childBlock p 1 1 = 6) :=
  ⟨existsUnique_centerParent neighborhood, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

example : ∃ p : IndexPlane, ∃ x y : ℤ, p.index x y = 103 := by
  obtain ⟨f, hf⟩ := tilesPlane_tileSet
  obtain ⟨p, _⟩ := exists_plane_eq hf
  have h := (tower p).every_tile 0 103
  exact ⟨p, by simpa only [(tower p).zero] using h⟩

/-! ### Canonical patch roles, carrier interior, and pointed realization -/

section CanonicalSection

open Cslib.WangTile.Robinson.Canonical Cslib.WangTile.Robinson.Carrier

example :
    scaffold.role ((canonicalPatch 0 seedNode).tile ⟨1, by simp [side]⟩ ⟨1, by simp [side]⟩) =
      .inactive ∧
    scaffold.role ((canonicalPatch 2 seedNode).tile ⟨9, by decide⟩ ⟨9, by decide⟩) = .corner ∧
    scaffold.role ((canonicalPatch 2 seedNode).tile ⟨8, by decide⟩ ⟨9, by decide⟩) = .active ∧
    scaffold.role ((canonicalPatch 2 seedNode).tile ⟨6, by decide⟩ ⟨5, by decide⟩) = .horizontal ∧
    scaffold.role ((canonicalPatch 2 seedNode).tile ⟨5, by decide⟩ ⟨6, by decide⟩) = .vertical := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [scaffold_role]; change ShadedSite.routeRole (ShadedSite.tile (site 0 seedNode 1 1)) = _
    rw [ShadedSite.routeRole_tile]; decide +kernel
  · rw [scaffold_role]; change ShadedSite.routeRole (ShadedSite.tile (site 2 seedNode 9 9)) = _
    rw [ShadedSite.corner_iff]; decide +kernel
  · rw [scaffold_role]; change ShadedSite.routeRole (ShadedSite.tile (site 2 seedNode 8 9)) = _
    rw [ShadedSite.routeRole_tile]; decide +kernel
  · rw [scaffold_role]; change ShadedSite.routeRole (ShadedSite.tile (site 2 seedNode 6 5)) = _
    rw [ShadedSite.horizontal_iff_role]; decide +kernel
  · rw [scaffold_role]; change ShadedSite.routeRole (ShadedSite.tile (site 2 seedNode 5 6)) = _
    rw [ShadedSite.vertical_iff_role]; decide +kernel

example :
    rowInterior 2 seedNode 5 6 = some true ∧
    rowInterior 2 seedNode 12 6 = some false ∧
    rowInterior 2 seedNode 6 6 = none ∧
    columnInterior 2 seedNode 6 5 = some true ∧
    (canonicalAddressing 2).point ⟨9, by decide⟩ ⟨9, by decide⟩ = (0, 0) := by
  refine ⟨by rw [rowInterior_seed_eq_selectedBorder 2 5 6 (by decide) (by decide)]; decide +kernel,
    by rw [rowInterior_seed_eq_selectedBorder 2 12 6 (by decide) (by decide)]; decide +kernel,
    by rw [rowInterior_seed_eq_selectedBorder 2 6 6 (by decide) (by decide)]; decide +kernel,
    by rw [columnInterior_seed_eq_selectedBorder 2 6 5 (by decide) (by decide)]; decide +kernel,
    (canonicalAddressing 2).corner_zero _ _ (by
      rw [canonicalAddressing_base_tile, scaffold_role, ShadedSite.routeRole_tile]
      decide +kernel)⟩

/-- `Node.rowInterior` and `Node.columnInterior` take `Fin 2` quarter coordinates, so `(2 : Fin 2)`
agrees with `0` rather than pairing `quadrantAt 2 0` with unreduced `ShadeBlock.at 2 0`. -/
example :
    let nRow : Node := ⟨49⟩
    let nCol : Node := ⟨13⟩
    nRow.rowInterior 0 0 = some false ∧
    nRow.rowInterior 1 0 = none ∧
    nRow.rowInterior 2 0 = nRow.rowInterior 0 0 ∧
    nRow.rowInterior 2 0 ≠ horizontalInteriorCode
      (selectedVerticalFor (components nRow.parent).thick
        (quadrantAt 2 0) (nRow.block.at 2 0)) ∧
    nCol.columnInterior 0 0 = some false ∧
    nCol.columnInterior 0 1 = none ∧
    nCol.columnInterior 0 2 = nCol.columnInterior 0 0 ∧
    nCol.columnInterior 0 2 ≠ verticalInteriorCode
      (selectedHorizontalFor (components nCol.parent).thick
        (quadrantAt 0 2) (nCol.block.at 0 2)) := by
  decide +kernel

private def crossEdge (x : ℤ) : ℕ := if x ≤ 0 then 2 else 3
private def crossTile (x y : ℤ) : WangTile :=
  ⟨crossEdge (y + 1), crossEdge y, crossEdge x, crossEdge (x + 1)⟩
private def crossPalette : List WangTile :=
  [2, 3].flatMap fun t => [2, 3].flatMap fun b => [2, 3].flatMap fun l => [2, 3].map fun r =>
    ⟨t, b, l, r⟩

example : TilesPlane (combine scaffold ⟨crossPalette, ⟨3, 2, 2, 3⟩⟩) := by
  apply scaffold_realizes
  refine ⟨crossTile, by simp [crossTile, crossEdge], fun x y => ⟨?_, rfl, rfl⟩⟩
  have h (z : ℤ) : crossEdge z = 2 ∨ crossEdge z = 3 := by unfold crossEdge; split <;> simp
  rcases h x with a | a <;> rcases h (x + 1) with b | b <;> rcases h y with c | c <;>
    rcases h (y + 1) with d | d <;> simp [crossTile, crossPalette, a, b, c, d]

private theorem parent_refine {fine : IndexPlane} (p : Parent fine) (a b : ℤ) (x y : ℕ) :
    refineIndexGrid (fun i j => p.coarse.index (a + i) (b + j)) x y =
      fine.index (p.offsetX.val + 2 * a + x) (p.offsetY.val + 2 * b + y) := by
  change childBlock (p.coarse.index (a + (x / 2 : ℕ)) (b + (y / 2 : ℕ)))
    ⟨x % 2, _⟩ ⟨y % 2, _⟩ = _
  rw [p.children]
  congr 1 <;> dsimp only <;> omega

example : ∃ (grid : ℕ → ℕ → Index) (fine : ℕ → ℕ → ShadeState),
    ValidShadeGrid (iterateRefine 2 grid) fine ∧
      (value fine cycleSource).isSome = true ∧ ValidShadeGrid grid (coarsen fine) := by
  obtain ⟨P⟩ := (nonempty_plane_iff _).mpr scaffold_tilesPlane
  let D := DecodedPlane.ofPlane P
  let R := QuarterPlane.regroup D.quarterPlane
  obtain ⟨p₁⟩ := nonempty_parent R.parent
  obtain ⟨p₂⟩ := nonempty_parent p₁.coarse
  let grid : ℕ → ℕ → Index := fun x y => p₂.coarse.index x y
  let a : ℤ := p₁.offsetX.val + 2 * p₂.offsetX.val
  let b : ℤ := p₁.offsetY.val + 2 * p₂.offsetY.val
  let fine := fun x y => (D.siteGrid R a b x y).shade
  have refined : iterateRefine 2 grid = fun (x y : ℕ) => R.parent.index (a + x) (b + y) := by
    have first : refineIndexGrid grid =
        fun (x y : ℕ) => p₁.coarse.index (p₂.offsetX.val + x) (p₂.offsetY.val + y) := by
      funext x y; simpa [grid] using parent_refine p₂ 0 0 x y
    funext x y
    change refineIndexGrid (refineIndexGrid grid) x y = _
    rw [first]
    exact parent_refine p₁ p₂.offsetX.val p₂.offsetY.val x y
  have valid : ValidShadeGrid (iterateRefine 2 grid) fine := by
    rw [refined]; exact (D.validGrid R a b).shadeValid
  have sourceLive : portPresent (fineGrid (grid 0 0)) cycleSource = true := by
    have south := (fixed_cycle (grid 0 0)).south_path (qx := 4) (by decide) (by decide)
    change hasHorizontal (componentAt (fineGrid (grid 0 0)) 4 3) (quadrantAt 4 3) = true at south
    change hasWest (componentAt (fineGrid (grid 0 0)) 4 3) (quadrantAt 4 3) = true
    simp only [hasWest, south, Bool.true_or]
  have live : portPresent (iterateRefine 2 grid) cycleSource = true := by
    have translated := (portPresent_two_block grid 0 0 cycleSource
      (by decide) (by decide)).symm.trans sourceLive
    simpa only [translatePort, Nat.mul_zero, Nat.zero_add] using translated
  exact ⟨grid, fine, valid, (value_isSome_eq_portPresent valid cycleSource).trans live,
    valid.coarsen⟩

end CanonicalSection

/-! ### Free-grid forcing and refutations -/

private abbrev oddGrid := iterateRefine 4 (fun _ _ => (0 : Index))

example :
    (∃ (source : Port) (parity : Bool), source ≠ ⟨6, 6, .west⟩ ∧
      BoundedPath oddGrid 16 16 source ⟨6, 6, .west⟩ parity) ∧
    portPresent oddGrid ⟨4, 4, .west⟩ = false ∧
    (¬ TilesPlane (combine scaffold ⟨[⟨0, 0, 0, 1⟩], ⟨0, 0, 0, 1⟩⟩)) ∧
    (¬ TilesPlane (combine scaffold ⟨[⟨0, 0, 0, 0⟩], ⟨1, 1, 1, 1⟩⟩)) := by
  refine ⟨?_, by decide +kernel, ?_, ?_⟩
  · obtain ⟨source, parity, sourceMem, path⟩ := odd_base_exists_boundedPath
      (target := ⟨6, 6, .west⟩) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel)
    refine ⟨source, parity, ?_, path⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at sourceMem
    rcases sourceMem with rfl | rfl | rfl | rfl <;> decide
  · intro h
    obtain ⟨sq⟩ := scaffold_forces ⟨[⟨0, 0, 0, 1⟩], ⟨0, 0, 0, 1⟩⟩ h 1
    have hi : (0 : Fin 2).val + 1 < 1 + 1 := by decide
    have h0 := sq.mem 0 0
    have h1 := sq.mem ⟨(0 : Fin 2).val + 1, hi⟩ 0
    have hm := sq.horizontal 0 0 hi
    simp only [List.mem_singleton] at h0 h1
    rw [h0, h1] at hm
    exact absurd hm (by decide)
  · intro h
    obtain ⟨sq⟩ := scaffold_forces ⟨[⟨0, 0, 0, 0⟩], ⟨1, 1, 1, 1⟩⟩ h 0
    have h0 := sq.mem 0 0
    rw [sq.corner] at h0
    simp at h0

/-! ### Red-path parity and light-board shading geometry -/

private def crossingGrid (_ _ : Nat) : Index := 13

private def crossingShades (x y : Nat) : ShadeState :=
  { west := if y % 2 == 1 then some .light else none
    east := if y % 2 == 1 then some .light else none
    south := if x % 2 == 1 then some .dark else none
    north := if x % 2 == 1 then some .dark else none }

example :
    Related true (some Shade.light) (some Shade.dark) ∧
    allowedFor .e .northeast ⟨some .light, some .light, some .light, some .light⟩ = false ∧
    (subdivideTileAt ⟨1, 2, 3, 4⟩ .southwest).right =
      (subdivideTileAt ⟨1, 2, 3, 4⟩ .southeast).left ∧
    (subdivideTileAt ⟨1, 2, 3, 4⟩ .southeast).right ≠
      (subdivideTileAt ⟨1, 2, 5, 4⟩ .southwest).left := by
  have hvalid : ValidShadeGrid crossingGrid crossingShades := by
    refine ⟨fun x y => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    cases hx : (x % 2 == 1) <;> cases hy : (y % 2 == 1) <;>
      simp [crossingGrid, crossingShades, locallyAllowed, allowedFor, components,
        quadrantAt, Quadrant.ofBits, hasWest, hasEast, hasSouth, hasNorth,
        hasHorizontal, hasVertical, cornerWest, cornerEast, cornerSouth, cornerNorth,
        redHorizontalAt, redVerticalAt, containsLine, Quadrant.xBit, Quadrant.yBit, hx, hy]
  have path : Path crossingGrid ⟨1, 1, .west⟩ ⟨1, 1, .south⟩ true :=
    .ofLink (.crossing 1 1 (by decide) (by decide))
  exact ⟨path.sound hvalid, by decide, rfl, by decide⟩

private def boardGrid (x y : Nat) : Index :=
  match x % 4, y % 4 with
  | 0, 0 => 0 | 3, 0 => 1 | 0, 3 => 2 | 3, 3 => 3
  | 1, 0 | 2, 0 => 22
  | 1, 3 | 2, 3 => 10
  | 0, 1 | 0, 2 => 14
  | 3, 1 | 3, 2 => 16
  | 1, 1 => 0 | 2, 1 => 1 | 1, 2 => 2 | 2, 2 => 3
  | _, _ => 0

private def boardShades (x y : Nat) : ShadeState :=
  let ls : Option Shade := some .light
  match x % 8, y % 8 with
  | 1, 1 => ⟨none, ls, none, ls⟩
  | 2, 1 | 3, 1 | 4, 1 | 5, 1 => ⟨ls, ls, none, none⟩
  | 6, 1 => ⟨ls, none, none, ls⟩
  | 1, 2 | 1, 3 | 1, 4 | 1, 5 => ⟨none, none, ls, ls⟩
  | 6, 2 | 6, 3 | 6, 4 | 6, 5 => ⟨none, none, ls, ls⟩
  | 1, 6 => ⟨none, ls, ls, none⟩
  | 2, 6 | 3, 6 | 4, 6 | 5, 6 => ⟨ls, ls, none, none⟩
  | 6, 6 => ⟨ls, none, ls, none⟩
  | 3, 3 => ⟨none, ls, none, ls⟩
  | 4, 3 => ⟨ls, none, none, ls⟩
  | 3, 4 => ⟨none, ls, ls, none⟩
  | 4, 4 => ⟨ls, none, ls, none⟩
  | _, _ => ⟨none, none, none, none⟩

private theorem boardShades_congr {a b a' b' : Nat} (ha : a % 8 = a' % 8) (hb : b % 8 = b' % 8) :
    boardShades a b = boardShades a' b' := by
  unfold boardShades; rw [ha, hb]

example :
    selectedHorizontalFor (componentAt boardGrid 3 2) (quadrantAt 3 2) (boardShades 3 2) = none ∧
    selectedHorizontalFor (componentAt boardGrid 3 3) (quadrantAt 3 3) (boardShades 3 3) =
      some .north ∧
    selectedHorizontalFor (componentAt boardGrid 3 3) (quadrantAt 3 3) (boardShades 3 3) ≠
      some .south ∧
    ValidShadeGrid boardGrid boardShades := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · have finite : ∀ x y : Fin 8,
        locallyAllowed ⟨boardGrid (x.val / 2) (y.val / 2), quadrantAt x.val y.val⟩
          (boardShades x.val y.val) = true := by decide
    have h := finite ⟨x % 8, Nat.mod_lt _ (by decide)⟩ ⟨y % 8, Nat.mod_lt _ (by decide)⟩
    have hx : (x % 8 / 2) % 4 = (x / 2) % 4 := by omega
    have hy : (y % 8 / 2) % 4 = (y / 2) % 4 := by omega
    have hgm (u v : Nat) : boardGrid u v = boardGrid (u % 4) (v % 4) := by simp [boardGrid]
    have hqm (u v : Nat) : quadrantAt u v = quadrantAt (u % 8) (v % 8) := by
      have hu : u % 8 % 2 = u % 2 := by omega
      have hv : v % 8 % 2 = v % 2 := by omega
      simp [quadrantAt, hu, hv]
    rw [hgm (x / 2), boardShades_congr (a' := x % 8) (b' := y % 8) (by omega) (by omega),
      hqm x, ← hx, ← hy, ← hgm]
    exact h
  · have finite : ∀ x y : Fin 8,
        (boardShades x.val y.val).east = (boardShades (x.val + 1) y.val).west := by decide
    have h := finite ⟨x % 8, Nat.mod_lt _ (by decide)⟩ ⟨y % 8, Nat.mod_lt _ (by decide)⟩
    rw [boardShades_congr (a := x) (a' := x % 8) (b := y) (b' := y % 8) (by omega) (by omega),
      boardShades_congr (a := x + 1) (a' := x % 8 + 1) (b := y) (b' := y % 8) (by omega) (by omega)]
    exact h
  · have finite : ∀ x y : Fin 8,
        (boardShades x.val y.val).north = (boardShades x.val (y.val + 1)).south := by decide
    have h := finite ⟨x % 8, Nat.mod_lt _ (by decide)⟩ ⟨y % 8, Nat.mod_lt _ (by decide)⟩
    rw [boardShades_congr (a := x) (a' := x % 8) (b := y) (b' := y % 8) (by omega) (by omega),
      boardShades_congr (a := x) (a' := x % 8) (b := y + 1) (b' := y % 8 + 1) (by omega) (by omega)]
    exact h

end CslibFrontierTests.WangTileRobinson
