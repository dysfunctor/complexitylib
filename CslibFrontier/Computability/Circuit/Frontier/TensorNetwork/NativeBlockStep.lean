/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockLayout

/-!
# The shrinking block invariant

At each call the machine reads its own graph, widths, grid, and residual guesses.
An interior call establishes the same invariant at its public successor addresses.
The terminal call reads the last guess row segment and numbers the specified terminal network.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep ForbiddenRows

variable {K : Type} [Field K] {n j port suffix : ℕ} {js : List ℕ}
  {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
  {Z : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}

/-- The dense numbered route immediately follows the old width tape. -/
structure InputRoutes (c : Cursor) {n j r : ℕ}
    (A : Level n (2 ^ j) (shrinkBits j r)) (mem : ℕ → ℕ) : Prop where
  endAt : c.widths + arcCount n j r + arcCount n j r ≤ c.base
  read : ∀ e, mem (c.widths + arcCount n j r + (arcNumber _ _ _ e).val) =
    (arcNumber _ _ _ (A.route e)).val

theorem InputRoutes.of_frame {c : Cursor} {n j r : ℕ} {L : Level n (2 ^ j) (shrinkBits j r)}
    {mem next : ℕ → ℕ} (routes : InputRoutes c L mem) (keep : ∀ a < c.base, next a = mem a) :
    InputRoutes c L next :=
  ⟨routes.endAt, fun e => (keep _ ((Nat.add_lt_add_left (arcNumber _ _ _ e).isLt _).trans_le
    routes.endAt)).trans (routes.read e)⟩

/-- The physical state needed by the next selected level. All lengths use the same cursor. -/
structure Ready (S : ShrinkGrid K) (c : Cursor) (shapes : ℕ) (step : ShrinkVertexStep A B)
    (after : ShrinkVertexHistory port suffix js B Z) (N : A.Network K) (M : Z.Network K)
    (mem : ℕ → ℕ) : Prop where
  matched : MatchesGuessTape S (.cons step after) N M
    (fun i col => mem (c.guesses + i.val * 8 + col.val))
  allocated : c.graph.Allocated n (2 ^ j) c.base
  holds : c.graph.Holds step mem
  widthEnd : c.widths + arcCount n j (laneBits port suffix js) ≤ c.base
  widthAt : ∀ e, mem (c.widths + (arcNumber _ _ _ e).val) = N.width e
  bounded : ∀ e, N.width e ≤ c.widthBound
  guessesEnd : c.guesses + guessRows port suffix (j :: js) n * 8 ≤ c.base
  shapesEnd : shapes + (S.resolution + 1) * (S.resolution + 1) ≤ c.base
  shapesAt : NativeGridAdmission.Holds S.resolution (fun z => (S.shape z).bound) shapes mem
  routing : InputRoutes c A mem

/-- The old network as physically addressed by the shrinking pass. -/
structure GraphInput {K : Type} (c : Cursor) {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K) (mem : ℕ → ℕ) : Prop where
  allocated : c.graph.Allocated n (2 ^ j) c.base
  holds : c.graph.Holds step mem
  widthEnd : c.widths + arcCount n j r ≤ c.base
  widthAt : ∀ e, mem (c.widths + (arcNumber n _ _ e).val) = N.width e

theorem GraphInput.of_frame {K : Type} {c : Cursor} {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    {step : ShrinkVertexStep A B} {N : A.Network K} {mem next : ℕ → ℕ}
    (input : GraphInput c step N mem) (frame : ∀ z < c.base, next z = mem z) :
    GraphInput c step N next := by
  exact ⟨input.allocated, c.graph.holds_of_agree step input.allocated input.holds frame,
    input.widthEnd, fun e => (frame _ ((Nat.add_lt_add_left (arcNumber _ _ _ e).isLt _).trans_le
      input.widthEnd)).trans (input.widthAt e)⟩

/-- The dense numbered tapes and departures of the selected child network. -/
structure ChildTapes {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} (step : ShrinkVertexStep A B) (a : Arena)
    (width : Arc (n * 2 ^ tagBits (2 ^ j)) out r → ℕ) (mem : ℕ → ℕ) : Prop where
  widths : ∀ e, mem (a.widths + (arcNumber _ _ _ e).val) = width e
  routes : ∀ e, mem (a.routes + (arcNumber _ _ _ e).val) =
    (arcNumber _ _ _ (B.route e)).val
  departureEnd : a.departureBase n j r + a.count ≤ a.widths
  departures : NativePairedDarts.DepartureImage step (a.departureBase n j r) mem

/-- Transport the child tapes through a later stage. -/
theorem ChildTapes.of_frame {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} {step : ShrinkVertexStep A B} {a : Arena}
    {width : Arc (n * 2 ^ tagBits (2 ^ j)) out r → ℕ} {mem next : ℕ → ℕ}
    (tapes : ChildTapes step a width mem) (count : n * 2 ^ tagBits (2 ^ j) * out * 2 ^ r = a.count)
    (adj : a.widths + a.count ≤ a.routes)
    (keep : ∀ k < a.routes + a.count, next k = mem k) : ChildTapes step a width next := by
  have within (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) : (arcNumber _ _ _ e).val < a.count :=
    (arcNumber _ _ _ e).isLt.trans_le count.le
  refine ⟨fun e => ?_, fun e => ?_, tapes.departureEnd, tapes.departures.of_prefix ?_⟩
  · have bound := (Nat.add_lt_add_left (within e) a.widths).trans_le adj
    exact (keep _ (bound.trans_le (Nat.le_add_right ..))).trans (tapes.widths e)
  · exact (keep _ (Nat.add_lt_add_left (within e) a.routes)).trans (tapes.routes e)
  · intro k hk
    rw [count] at hk
    exact keep k (hk.trans_le (tapes.departureEnd.trans
      ((Nat.le_add_right ..).trans (adj.trans (Nat.le_add_right ..)))))

/-- The shared grid and the fixed admission instructions are valid at this word size. -/
structure GridBounds {K : Type} (S : ShrinkGrid K) (w : ℕ) : Prop where
  constant : Fits w 80
  resolution : 0 < S.resolution
  power : 0 < S.power
  product : Fits w (S.power * S.resolution)

private theorem width_input {S : ShrinkGrid K} {c : Cursor} {shapes : ℕ}
    {step : ShrinkVertexStep A B} {after : ShrinkVertexHistory port suffix js B Z}
    {N : A.Network K} {M : Z.Network K} {mem : ℕ → ℕ}
    (h : Ready S c shapes step after N M mem) (e : Fin (arcCount n j (laneBits port suffix js))) :
    mem (c.widths + e.val) = N.width ((arcNumber n _ _).symm e) := by
  simpa only [Equiv.apply_symm_apply] using h.widthAt ((arcNumber n _ _).symm e)

/-- Every cell through the numbered route array lies below the next allocation frontier. -/
theorem tapes_before_advance {K : Type} (S : ShrinkGrid K) (c : Cursor) (n j next tail : ℕ) :
    let a := arena n j (shrinkBits next tail) (2 ^ next) c.base
    a.routes + a.count ≤ (advance S c n j next tail).base := by
  intro a
  change a.routes + a.count ≤ NativeNextLabels.frontier _ _ _
  dsimp only [a, advance, NativeChildGraph.rawGraph, NativeNextLabels.frontier,
    NativeNextLabels.scratchBase, NativeNextLabels.labelBase]
  omega

theorem base_before_routes (n j r out base : ℕ) : base ≤ (arena n j r out base).routes := by
  exact (base_before_rankBase ..).trans (rankBase_before_routes ..)

/-- The selected grid carries the exact private admission words at their original addresses. -/
def StoredGrid {K : Type} [Field K] (S : ShrinkGrid K) {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A B) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))) (c : Cursor) (mem : ℕ → ℕ) : Prop :=
  let count := bundleCount n j r * (3 * quarter (2 ^ j))
  c.guesses + count * 8 ≤ c.base ∧
    ∃ grid : S.SelectedGridTerm (step.inputNetwork N) term, ∀ (i : Fin count) e,
      ((grid.choice (step.motifAt i)).val e).val =
        mem (c.guesses + i.val * 8 + (NativeAdmission.supplyOrder.symm e).val)

theorem StoredGrid.of_frame {K : Type} [Field K] {S : ShrinkGrid K} {n j r out : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    {step : ShrinkVertexStep A B} {N : A.Network K}
    {term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (tagNumbers (tagBits (2 ^ j))))} {c : Cursor} {old newMem : ℕ → ℕ}
    (stored : StoredGrid S step N term c old) (frame : ∀ addr < c.base, newMem addr = old addr) :
    StoredGrid S step N term c newMem := by
  obtain ⟨cap, grid, words⟩ := stored
  refine ⟨cap, grid, fun i e => (words i e).trans (frame _ ?_).symm⟩
  have hi := i.isLt
  have he := (NativeAdmission.supplyOrder.symm e).isLt
  omega

/-- A uniform interior program establishing the complete invariant for its successor. -/
def InteriorPass (p : Params) (program : ℕ → ℕ → Code .exact (Interior p)) : Prop :=
  ∀ {K : Type} [Field K] (S : ShrinkGrid K) (c : Cursor) {n j next port suffix w shapes : ℕ}
    {js : List ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (shrinkBits next (laneBits port suffix js)))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ next) (shrinkBits next (laneBits port suffix js))}
    {D : Level ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ tagBits (2 ^ next))
      (2 ^ js.headD port) (laneBits port suffix js)}
    {Z : Level (beforeRefresh js ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ tagBits (2 ^ next)))
      (2 ^ port) (port + suffix)}
    (step : ShrinkVertexStep A B) (nextStep : ShrinkVertexStep B D)
    (later : ShrinkVertexHistory port suffix js D Z) (N : A.Network K) (M : Z.Network K)
    (mem : ℕ → ℕ),
    let tail := laneBits port suffix js
    let r := shrinkBits next tail
    let a := arena n j r (2 ^ next) c.base
    let d := advance S c n j next tail
    let x := interiorState S p c n j next tail shapes mem
    Ready S c shapes step (.cons nextStep later) N M mem → GridBounds S w →
    Arithmetic S w n j r (2 ^ next) c.widthBound c.base → Fits w d.base →
    Fits w (2 ^ tagBits (2 ^ next)) → x.Bounded w →
    ∃ z, ExecWithin w (program j next) x z (interiorTime p n j next tail) ∧
      (∀ k < c.base, z.mem k = mem k) ∧
      ∃ term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ next)
          (cyclicTag (tagNumbers (tagBits (2 ^ j)))),
        term.order = relativeBundleOrder step.geometry ∧ step.layout = cheaperLayout term.width ∧
        StoredGrid S step N term c mem ∧
        (∀ m e, term.width m e ≤ (c.widthBound + 1) * S.fieldFactor) ∧
        Rows step a term.width N z.mem ∧
        NativePairedDarts.DepartureImage step (a.departureBase n j r) z.mem ∧
        Ready S d shapes nextStep later (step.outputNumbering.network term.network) M z.mem

theorem exists_interior : ∃ (p : Params) (program : ℕ → ℕ → Code .exact (Interior p)),
    InteriorPass p program := by
  obtain ⟨k, l, r, C, H, program, build⟩ := NativeShrinkTransition.exists_history_step
  let p : Params := ⟨k,l,r,C,H⟩
  refine ⟨p, program, ?_⟩
  intro K inst S c n j next port suffix w shapes js A B D Z step nextStep later N M mem
    tail bits a d x input grid arithmetic room tags fit
  obtain ⟨mass, lanes, stride, envelope, budget⟩ := arithmetic
  obtain ⟨z, run, owned, graph, _, _, shape,
    ⟨term, order, layout, selected, widths, matched, bound, ws, cuts, supplies, demands, pieces⟩,
    routes, departures, ids, old, _, _⟩ :=
    build S c.graph step nextStep later N M _ mem input.matched
    (fun _ _ => rfl) input.allocated input.holds input.widthEnd (width_input input) input.bounded
    mass lanes stride grid.constant input.guessesEnd input.shapesEnd input.shapesAt
    grid.resolution grid.power grid.product room envelope tags budget fit
  have addr := tapes_before_advance S c n j next tail
  change a.routes + a.count ≤ d.base at addr
  have orig := base_before_routes n j bits (2 ^ next) c.base
  change c.base ≤ a.routes at orig
  have interval : a.widths + a.count = a.routes := rfl
  have guesses := input.guessesEnd
  change c.guesses + (a.motifs + guessRows port suffix (next :: js) _) * 8 ≤ c.base at guesses
  rw [order] at demands
  refine ⟨z, run.mono ?_, old, term, order, layout,
    ⟨by change c.guesses + a.motifs * 8 ≤ c.base; omega, selected⟩, widths,
    ⟨cuts, ids, supplies, demands, pieces⟩, departures, matched, owned, graph,
    ?_, ws, bound, ?_, input.shapesEnd.trans (by omega), shape, ?_⟩
  · dsimp only [interiorTime, levelTime, p, tail]
    omega
  · change a.widths + a.count ≤ d.base
    omega
  · change c.guesses + a.motifs * 8 + guessRows port suffix (next :: js) _ * 8 ≤ d.base
    rw [Nat.add_mul] at guesses
    omega
  · exact ⟨addr, routes⟩

/-- A bounded banked input supplies a bounded state to its first program. -/
theorem bounded_left {r s w : ℕ} {x : Data r} {values : Fin s → ℕ}
    (fit : (NativeOrdered.banks x values).Bounded w) : x.Bounded w :=
  ⟨fun i => (Fin.append_left x.regs values i) ▸ fit.1 (Fin.castAdd s i), fit.2⟩

/-- The last level before refresh supplies the terminal network named by the history. -/
def TerminalPass (p : Params) (program : ℕ → ℕ → Code .exact (Terminal p)) : Prop :=
  ∀ {K : Type} [Field K] (S : ShrinkGrid K) (c : Cursor) {n j port suffix w shapes : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (port + suffix))}
    {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ port) (port + suffix)}
    (step : ShrinkVertexStep A B) (N : A.Network K) (M : B.Network K) (mem : ℕ → ℕ),
    let r := port + suffix
    let a := arena n j r (2 ^ port) c.base
    let x := terminalState S p c n j r (2 ^ port) shapes mem
    Ready S c shapes step (.nil B) N M mem → GridBounds S w →
    Arithmetic S w n j r (2 ^ port) c.widthBound c.base → Fits w (a.routes + a.count) →
    x.Bounded w → ∃ z, ExecWithin w (program j (2 ^ port)) x z (terminalTime p n j r (2 ^ port)) ∧
      (∀ e, z.mem (a.widths + (arcNumber _ _ _ e).val) = M.width e) ∧
      (∀ e, z.mem (a.routes + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ (B.route e)).val) ∧
      (∀ k < c.base, z.mem k = mem k) ∧
      ∃ term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ port)
          (cyclicTag (tagNumbers (tagBits (2 ^ j)))),
        M = step.outputNumbering.network term.network ∧
        term.order = relativeBundleOrder step.geometry ∧ step.layout = cheaperLayout term.width ∧
        StoredGrid S step N term c mem ∧
        (∀ m e, term.width m e ≤ (c.widthBound + 1) * S.fieldFactor) ∧
        Rows step a term.width N z.mem ∧
        NativePairedDarts.DepartureImage step (a.departureBase n j r) z.mem

theorem exists_terminal : ∃ (p : Params) (program : ℕ → ℕ → Code .exact (Terminal p)),
    TerminalPass p program := by
  obtain ⟨k,l,r,C,H,program,build⟩ := NativeTerminalTransition.exists_builder
  let p : Params := ⟨k,l,r,C,H⟩
  refine ⟨p, program, ?_⟩
  intro K inst S c n j port suffix w shapes A B step N M mem bits a x input grid arithmetic room fit
  obtain ⟨mass, lanes, stride, envelope, budget⟩ := arithmetic
  obtain ⟨term, order, layout, hM, data, words⟩ := MatchesGuessTape.read_terminal S step N M _
    mem input.matched (fun _ _ => rfl)
  have fit' : (prefixState S p c n j bits (2 ^ port) shapes mem).Bounded w :=
    bounded_left fit
  have guessEnd := input.guessesEnd
  change c.guesses + (a.motifs + 0) * 8 ≤ c.base at guessEnd
  obtain ⟨z, run, ws, rs, departures, cuts, ids, supplies, demands, pieces, old, _, _⟩ :=
    build S c.graph step N mem term data order layout words input.allocated input.holds
      input.widthEnd (width_input input) input.bounded mass lanes stride grid.constant
      (by change c.guesses + a.motifs * 8 ≤ c.base; simpa only [Nat.add_zero] using guessEnd)
      input.shapesEnd input.shapesAt grid.resolution
      grid.power grid.product (Nat.two_pow_pos port) room envelope budget fit'
  rw [order] at demands
  exact ⟨z, run.mono (by dsimp only [terminalTime, levelTime, p, bits]; omega),
    hM.symm ▸ ws, rs, old, term, hM, order, layout,
    ⟨by
      change c.guesses + a.motifs * 8 ≤ c.base
      simpa only [Nat.add_zero] using guessEnd, data, words⟩,
    NativeGraphAdmission.selected_supply_le step N term data input.bounded,
    ⟨cuts, ids, supplies, demands, pieces⟩, departures⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
