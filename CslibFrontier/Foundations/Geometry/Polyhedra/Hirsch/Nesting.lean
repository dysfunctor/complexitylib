/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Episode
public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Programs

/-!
# Projections, program banks, and recursive episode nesting

Lifts crossing bounds, broken paths, transfers, and episode drivers along time-preserving linear
projections (`Cslib.Polyhedra.Hirsch.Projection`), defines join-closed program banks
(`Cslib.Polyhedra.Hirsch.Bank`), and proves the recursive nesting theorem
(`Cslib.Polyhedra.Hirsch.nest`) that multiplies crossing cost by `windows` at each depth while
growing package size and rows by `2 * buckets + 1`:

* `Cslib.Polyhedra.Hirsch.Projection`: time-preserving linear map sending one admissible region
  into another, pulling back `Broken`, `CrossingBound`, `Transfer`, and `Driver`.
* `Cslib.Polyhedra.Hirsch.Bank`, `Package.Fits`, `Package.join_fits`: join-closed families of
  programs with size/row/span budgets.
* `Cslib.Polyhedra.Hirsch.childEpisodes`, `nestCost`, `nestCost_lower`, `nest`: `depth`-level
  recursive driver nesting.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Projection`, `Projection.driver`, `Package.projection`: time-preserving
  region projections and driver pullback.
* `Cslib.Polyhedra.Hirsch.Bank`, `Package.Fits`, `Package.Hard`: join-closed program banks,
  budgeted packages, and per-episode crossing hardness.
* `Cslib.Polyhedra.Hirsch.Drivers`, `childEpisodes`, `nestCost`: episode driver families,
  overlap child episodes, and recursive cost recurrence.

## Main results

* `Cslib.Polyhedra.Hirsch.CrossingBound.mono`, `CrossingBound.subset`: monotonicity of crossing
  bounds in cost and region.
* `Cslib.Polyhedra.Hirsch.Projection.broken`, `Projection.bound`, `Projection.transfer`:
  pullback of `Broken`, `CrossingBound`, and `Transfer`.
* `Cslib.Polyhedra.Hirsch.Package.Fits.mono`, `Package.join_fits`, `Phases.contains_overlap`,
  `nestCost_lower`, `nest`: join budget bounds and the recursive nesting theorem.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Nesting` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

variable {Coord Inner : Type*}
  {region : Set (Timed Coord)} {inner : Set (Timed Inner)} {lo hi : ℝ} {cost : ℕ}

/-- Decreasing the target cost preserves `CrossingBound`. -/
theorem CrossingBound.mono {small : ℕ} (hc : CrossingBound region lo hi cost) (hs : small ≤ cost) :
    CrossingBound region lo hi small := fun len pts hp hh => hs.trans (hc len pts hp hh)

/-- Restricting to a subset preserves `CrossingBound`. -/
theorem CrossingBound.subset {sub : Set (Timed Coord)} (hc : CrossingBound region lo hi cost)
    (hs : sub ⊆ region) : CrossingBound sub lo hi cost :=
  fun len pts hp => hc len pts (fun idx => (hp idx).trans hs)

/-- A time-preserving linear map sending `region` into `inner`. -/
structure Projection (region : Set (Timed Coord)) (inner : Set (Timed Inner)) where
  /-- Underlying linear map on spacetime. -/
  lin : Timed Coord →ₗ[ℝ] Timed Inner
  /-- Preservation of the time coordinate. -/
  preserves : ∀ pt, (lin pt).1 = pt.1
  /-- Region containment. -/
  maps : MapsTo lin region inner

namespace Projection

variable (proj : Projection region inner)

/-- A `Projection` maps `Broken` paths in `region` to `Broken` paths in `inner`. -/
theorem broken [Finite Coord] [Finite Inner] {path cuts a b} (hp : Broken region path cuts a b) :
    Broken inner (proj.lin ∘ path) cuts a b := by
  let := Fintype.ofFinite Coord
  let := Fintype.ofFinite Inner
  refine ⟨proj.lin.continuous_of_finiteDimensional.comp hp.continuous,
    proj.maps.comp hp.inside, fun s t hs hst ht hz => ?_⟩
  change segment ℝ (proj.lin.toAffineMap (path s)) (proj.lin.toAffineMap (path t)) ⊆ _
  rw [← image_segment, image_comp]
  exact image_mono (hp.chord s t hs hst ht hz)

include proj in
/-- Pulling back a `CrossingBound` along a `Projection`. -/
theorem bound (hc : CrossingBound inner lo hi cost) : CrossingBound region lo hi cost := by
  intro len pts hp hs
  apply hc len (proj.lin ∘ pts)
  · intro idx
    change segment ℝ (proj.lin.toAffineMap _) (proj.lin.toAffineMap _) ⊆ _
    rw [← image_segment]
    exact (image_mono (hp idx)).trans proj.maps.image_subset
  · simpa only [Function.comp_apply, proj.preserves] using hs

/-- Pulling back a `Transfer` bound along a `Projection`. -/
theorem transfer [Finite Coord] [Finite Inner] {read phase}
    (hc : Transfer inner read phase lo hi cost) :
    Transfer region (read ∘ proj.lin) phase lo hi cost := by
  intro path cuts a b hp hab hm hs
  apply hc _ _ _ _ (proj.broken hp) hab _ hs
  simpa only [Function.comp_apply, proj.preserves] using hm

/-- Pulling back an episode `Driver` along a `Projection`. -/
def driver [Finite Coord] [Finite Inner] {buckets windows}
    (dr : Driver inner lo hi buckets windows cost) :
    Driver region lo hi buckets windows cost where
  phase := dr.phase
  contained := dr.contained
  read bucket := dr.read bucket ∘ proj.lin
  continuous bucket := by
    let := Fintype.ofFinite Coord
    let := Fintype.ofFinite Inner
    exact (dr.continuous bucket).comp proj.lin.continuous_of_finiteDimensional
  work := dr.work
  anchors _ hf _ hl he he' := dr.anchors _ (proj.maps hf) _ (proj.maps hl)
    ((proj.preserves _).trans he) ((proj.preserves _).trans he')
  early bucket idx := proj.transfer (dr.early bucket idx)
  late bucket idx := proj.transfer (dr.late bucket idx)
  band bucket idx := proj.transfer (dr.band bucket idx)

end Projection

-- mono-type: Package.join bundles Coord in Type
/-- Component projection from `Package.join seq` onto `seq idx`. -/
def Package.projection {Index : Type} [Fintype Index] (seq : Index → Package)
    (limit : ℕ) (idx : Index) :
    Projection ((Package.join seq).region limit) ((seq idx).region limit) :=
  ⟨Package.projectPoint seq idx, fun _ => rfl, fun _ hh => Package.join_admissible seq hh idx⟩

/-- A family of accepted `Program`s closed under finite disjoint joins. -/
structure Bank where
  /-- Predicate selecting accepted programs. -/
  accepts : Program → Prop
  /-- Closure under finite disjoint joins. -/
  join : ∀ {Index : Type} [Fintype Index] (seq : Index → Program),
    (∀ idx, accepts (seq idx)) → accepts (Program.join seq)

/-- Package `pkg` belongs to `bank` and fits within coordinate `size`, row count `rows`, and
per-row ancestor `span`. -/
def Package.Fits (pkg : Package) (bank : Bank) (size rows span : ℕ) : Prop :=
  bank.accepts pkg.prog ∧ pkg.size ≤ size ∧ pkg.rows ≤ rows ∧ ∀ row, pkg.span row ≤ span

/-- Enlarging size, row, and span budgets preserves `Package.Fits`. -/
theorem Package.Fits.mono {pkg bank size rows span size' rows' span'}
    (hf : Package.Fits pkg bank size rows span) (hs : size ≤ size') (hr : rows ≤ rows')
    (ht : span ≤ span') : pkg.Fits bank size' rows' span' :=
  ⟨hf.1, hf.2.1.trans hs, hf.2.2.1.trans hr, fun row => (hf.2.2.2 row).trans ht⟩

-- mono-type: Package.join bundles Coord and Row in Type
/-- Disjointly joining `|Index|` fitting packages multiplies size and rows by `|Index|` while
keeping `span` unchanged. -/
theorem Package.join_fits {Index : Type} [Fintype Index] {seq : Index → Package}
    {bank size rows span} (hf : ∀ idx, (seq idx).Fits bank size rows span) :
    (Package.join seq).Fits bank (Fintype.card Index * size) (Fintype.card Index * rows) span := by
  refine ⟨bank.join _ (fun idx => (hf idx).1), ?_, ?_, ?_⟩
  · rw [join_size]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun idx _ => (hf idx).2.1)
  · rw [join_rows]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun idx _ => (hf idx).2.2.1)
  · rintro ⟨idx, row⟩
    rw [join_span]
    exact (hf idx).2.2.2 row

/-- Each overlap subinterval of `Phases` has positive width and sits inside
`[bandLeft, bandRight]`. -/
theorem Phases.contains_overlap (ph : Phases) (side : Bool) :
    ph.bandLeft ≤ ph.overlapLeft side ∧ ph.overlapLeft side < ph.overlapRight side ∧
      ph.overlapRight side ≤ ph.bandRight := by
  cases side <;> simp [overlapLeft, overlapRight, ph.early, ph.late,
    (ph.early.trans ph.ordered).le, (ph.ordered.trans ph.late).le]

variable {count buckets windows : ℕ}

/-- A `Driver` assigned to every episode in an `Episodes count` family. -/
abbrev Drivers (region : Set (Timed Coord)) (episodes : Episodes count)
    (buckets windows cost : ℕ) :=
  ∀ idx, Driver region (episodes.left idx) (episodes.right idx) buckets windows cost

/-- Extracting the overlap sub-episodes for a fixed `(bucket, side)` letter across all episodes. -/
def childEpisodes {episodes : Episodes count} (dr : Drivers region episodes buckets windows cost)
    (letter : Fin buckets × Bool) : Episodes count where
  left idx := ((dr idx).phase letter.1).overlapLeft letter.2
  right idx := ((dr idx).phase letter.1).overlapRight letter.2
  positive idx := ((episodes.positive idx).trans ((dr idx).contained _).1).trans_le
    (((dr idx).phase _).contains_overlap _).1
  width idx := (((dr idx).phase _).contains_overlap _).2.1
  interior idx := (((dr idx).phase _).contains_overlap _).2.2.trans_lt
    (((dr idx).contained _).2.trans (episodes.interior idx))
  ordered := by
    intro first last hh
    exact ((((dr first).phase _).contains_overlap _).2.2.trans_lt ((dr first).contained _).2).trans
      (((episodes.ordered hh).trans ((dr last).contained _).1).trans_le
        (((dr last).phase _).contains_overlap _).1)

/-- Package `pkg` is `Hard` for `episodes` at `limit` and `cost` when its program is `Large limit`
and every episode has crossing bound `cost + 1`. -/
def Package.Hard (pkg : Package) (limit : ℕ) (episodes : Episodes count) (cost : ℕ) : Prop :=
  pkg.prog.Large limit ∧ ∀ idx, CrossingBound (pkg.region limit)
    (episodes.left idx) (episodes.right idx) (cost + 1)

/-- Cost recurrence achieved by `depth` levels of driver nesting starting from terminal cost
`mult`. -/
def nestCost (windows cost mult : ℕ) : ℕ → ℕ
  | 0 => mult
  | depth + 1 => windows * min cost (nestCost windows cost mult depth)

/-- Closed-form lower bound `min (windows * cost) (mult * windows ^ depth) ≤ nestCost`. -/
theorem nestCost_lower (windows cost mult depth : ℕ) (hw : 1 ≤ windows) :
    min (windows * cost) (mult * windows ^ depth) ≤ nestCost windows cost mult depth := by
  induction depth with
  | zero => simp [nestCost]
  | succ depth ih =>
    rw [nestCost, mul_min, pow_succ']
    refine le_min (min_le_left _ _) (le_trans ?_ (Nat.mul_le_mul_left windows ih))
    rw [mul_min, mul_left_comm windows mult]
    exact min_le_min (Nat.le_mul_of_pos_left _ hw) le_rfl

/-- `depth` levels of recursive driver nesting build a fitting package of size/rows scaled by
`(2 * buckets + 1) ^ depth` achieving crossing hardness `nestCost windows cost mult depth`. -/
theorem nest {bank : Bank} {size rows span limit mult : ℕ} (hb : 0 < buckets)
    (terminal : ∀ episodes : Episodes count, ∃ pkg : Package,
      pkg.Fits bank size rows span ∧ pkg.Hard limit episodes mult)
    (drive : ∀ episodes : Episodes count, ∃ pkg : Package,
      pkg.Fits bank size rows span ∧
      Nonempty (Drivers (pkg.region limit) episodes buckets windows cost))
    (depth : ℕ) (episodes : Episodes count) :
    ∃ pkg : Package,
      pkg.Fits bank ((2 * buckets + 1) ^ depth * size) ((2 * buckets + 1) ^ depth * rows) span ∧
      pkg.Hard limit episodes (nestCost windows cost mult depth) := by
  classical
  induction depth generalizing episodes with
  | zero => simpa [nestCost] using terminal episodes
  | succ depth ih =>
    obtain ⟨root, hf, ⟨dr⟩⟩ := drive episodes
    choose child hfit hhard using fun letter => ih (childEpisodes dr letter)
    let seq : Option (Fin buckets × Bool) → Package := fun opt => opt.elim root child
    have hall : ∀ idx, (seq idx).Fits bank ((2 * buckets + 1) ^ depth * size)
        ((2 * buckets + 1) ^ depth * rows) span := by
      rintro (_ | letter)
      · exact hf.mono (Nat.le_mul_of_pos_left _ (by positivity))
          (Nat.le_mul_of_pos_left _ (by positivity)) le_rfl
      · exact hfit letter
    let letter : Fin buckets × Bool := (⟨0, hb⟩, false)
    refine ⟨Package.join seq, ?_, Program.join_large _ (some letter) (hhard letter).1, ?_⟩
    · simpa [pow_succ', mul_assoc, Nat.mul_comm buckets 2] using Package.join_fits hall
    intro idx
    let lift := (Package.projection seq limit none).driver (dr idx)
    refine lift.crossing (episodes.width idx) (fun bucket side => ?_)
    exact (Package.projection seq limit (some (bucket, side))).bound ((hhard (bucket, side)).2 idx)

end Cslib.Polyhedra.Hirsch
