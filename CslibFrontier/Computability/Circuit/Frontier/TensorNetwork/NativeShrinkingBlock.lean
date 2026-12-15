/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockStep

/-!
# Executing a whole nonempty shrinking block

Each interior program advances the actual graph and the cursor into the same history's
guess tape. The final program writes the terminal network named by that history. Every
level's cut rows and original motif identifiers remain available in the final memory.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry SixPartyLayout ShrinkVertexStep

/-- The register banks needed after the first degree is specified. -/
def registers (i t : Params) : List ℕ → ℕ
  | [] => Terminal t
  | _ :: js => Interior i + registers i t js

/-- Unroll the public degree list with one terminal pass. -/
def code {i t : Params} (inside : ℕ → ℕ → Code .exact (Interior i))
    (finish : ℕ → ℕ → Code .exact (Terminal t)) (port : ℕ) :
    (js : List ℕ) → ℕ → Code .exact (registers i t js)
  | [], j => finish j (2 ^ port)
  | next :: js, j => NativeOrdered.followedBy (inside j next) (code inside finish port js next)

/-- Public initial register words. The choice of history appears only in the memory relation. -/
def arguments {K : Type} (S : ShrinkGrid K) (i t : Params) (port suffix shapes : ℕ) :
    (js : List ℕ) → ℕ → ℕ → Cursor → Fin (registers i t js) → ℕ
  | [], n, j, c => (terminalState S t c n j (port + suffix) (2 ^ port) shapes (fun _ => 0)).regs
  | next :: js, n, j, c =>
    let tail := laneBits port suffix js
    Fin.append (interiorState S i c n j next tail shapes (fun _ => 0)).regs
      (arguments S i t port suffix shapes js (n * 2 ^ tagBits (2 ^ j)) next
        (advance S c n j next tail))

/-- Sum of the native clocks over all levels of a nonempty block. -/
def time (i t : Params) (port suffix : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], n, j => terminalTime t n j (port + suffix) (2 ^ port)
  | next :: js, n, j => interiorTime i n j next (laneBits port suffix js) +
    time i t port suffix js (n * 2 ^ tagBits (2 ^ j)) next

/-- Terminal output addresses computed before the machine reads the first guess. -/
def finalArena {K : Type} (S : ShrinkGrid K) (port suffix : ℕ) : List ℕ → ℕ → ℕ → Cursor → Arena
  | [], n, j, c => arena n j (port + suffix) (2 ^ port) c.base
  | next :: js, n, j, c => finalArena S port suffix js (n * 2 ^ tagBits (2 ^ j)) next
      (advance S c n j next (laneBits port suffix js))

/-- Word bounds for the actual successive public allocations and arithmetic instructions. -/
def Room {K : Type} (S : ShrinkGrid K) (w port suffix : ℕ) : List ℕ → ℕ → ℕ → Cursor → Prop
  | [], n, j, c =>
    let a := arena n j (port + suffix) (2 ^ port) c.base
    Arithmetic S w n j (port + suffix) (2 ^ port) c.widthBound c.base ∧ Fits w (a.routes + a.count)
  | next :: js, n, j, c =>
    let tail := laneBits port suffix js
    let d := advance S c n j next tail
    Arithmetic S w n j (shrinkBits next tail) (2 ^ next) c.widthBound c.base ∧
      Fits w d.base ∧ Fits w (2 ^ tagBits (2 ^ next)) ∧
      Room S w port suffix js (n * 2 ^ tagBits (2 ^ j)) next d

/-- Rows of every actual selected term, interpreted on the child that the preceding term built. -/
def Retained {K : Type} [Field K] (S : ShrinkGrid K) {port suffix : ℕ} :
    {js : List ℕ} → {n : ℕ} → {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {Z : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A Z → A.Network K → Z.Network K →
    Cursor → (ℕ → ℕ) → Prop
  | [], _, _, _, .nil _, N, M, _, _ => M = N
  | j :: js, n, _, _, .cons step after, N, M, c, mem =>
    let r := laneBits port suffix js
    let out := 2 ^ js.headD port
    let a := arena n j r out c.base
    ∃ term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
        (cyclicTag (tagNumbers (tagBits (2 ^ j)))),
      term.order = relativeBundleOrder step.geometry ∧ step.layout = cheaperLayout term.width ∧
      StoredGrid S step N term c mem ∧
      (∀ m e, term.width m e ≤ (c.widthBound + 1) * S.fieldFactor) ∧
      GraphInput c step N mem ∧ Rows step a term.width N mem ∧
      ChildTapes step a (step.outputNumbering.network term.network).width mem ∧
      Retained S after (step.outputNumbering.network term.network) M
        (advance S c n j (js.headD port) (laneBits port suffix js.tail)) mem
termination_by structural history => history

/-- The dense input routes used by each shrinking visit remain in the stage memory. -/
def RoutesRetained {K : Type} (S : ShrinkGrid K) {port suffix : ℕ} :
    {js : List ℕ} → {n : ℕ} → {A : Level n (2 ^ js.headD port) (laneBits port suffix js)} →
    {Z : Level (beforeRefresh js n) (2 ^ port) (port + suffix)} →
    ShrinkVertexHistory port suffix js A Z → Cursor → (ℕ → ℕ) → Prop
  | [], _, _, _, .nil _, _, _ => True
  | j :: js, n, A, _, .cons _ after, c, mem =>
    InputRoutes c A mem ∧
      RoutesRetained S after (advance S c n j (js.headD port) (laneBits port suffix js.tail)) mem
termination_by structural history => history

-- Unfold the banked input only at the chosen head of the recursive history.
private theorem execute {i t : Params} {inside : ℕ → ℕ → Code .exact (Interior i)}
    {finish : ℕ → ℕ → Code .exact (Terminal t)} (interior : InteriorPass i inside)
    (terminal : TerminalPass t finish) {K : Type} [Field K] (S : ShrinkGrid K)
    (w port suffix shapes : ℕ) (grid : GridBounds S w) (js : List ℕ) :
    ∀ {n j : ℕ} {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
      {Z : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
      (c : Cursor) (step : ShrinkVertexStep A B) (after : ShrinkVertexHistory port suffix js B Z)
      (N : A.Network K) (M : Z.Network K) (mem : ℕ → ℕ),
      let x : Data (registers i t js) := ⟨arguments S i t port suffix shapes js n j c, mem⟩
      let a := finalArena S port suffix js n j c
      Ready S c shapes step after N M mem → Room S w port suffix js n j c → x.Bounded w →
      ∃ z, ExecWithin w (code inside finish port js j) x z (time i t port suffix js n j) ∧
        (∀ e, z.mem (a.widths + (arcNumber _ _ _ e).val) = M.width e) ∧
        (∀ e, z.mem (a.routes + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ (Z.route e)).val) ∧
        (∀ addr < c.base, z.mem addr = mem addr) ∧ Retained S (.cons step after) N M c z.mem ∧
        RoutesRetained S (.cons step after) c z.mem := by
  induction js with
  | nil =>
    intro n j A B Z c step after N M mem x a ready room fit
    cases after with
    | nil =>
      obtain ⟨arith, space⟩ := room
      have init : terminalState S t c n j (port + suffix) (2 ^ port) shapes mem = x :=
        terminal_with_memory ..
      obtain ⟨z, run, ws, rs, old, term, eq, order, layout, selected, widths, rows, departures⟩ :=
        terminal S c step N M mem ready grid arith space (init.symm ▸ fit)
      have graph : GraphInput c step N mem :=
        ⟨ready.allocated, ready.holds, ready.widthEnd, ready.widthAt⟩
      exact ⟨z, init ▸ run, ws, rs, old,
        ⟨term, order, layout, selected.of_frame old, widths, graph.of_frame old, rows,
          ⟨eq.symm ▸ ws, rs, departure_before_widths .., departures⟩, eq⟩,
        ready.routing.of_frame old, True.intro⟩
  | cons next js ih =>
    intro n j A B Z c step after N M mem x a ready room fit
    cases after with
    | cons nextStep later =>
      let tail := laneBits port suffix js
      let nodes := n * 2 ^ tagBits (2 ^ j)
      let d := advance S c n j next tail
      let head := interiorState S i c n j next tail shapes mem
      let rest := arguments S i t port suffix shapes js nodes next d
      have init : x = NativeOrdered.banks head rest := by
        dsimp only [head]
        rw [interior_with_memory S i c n j next tail shapes mem]
        dsimp only [x, arguments, NativeOrdered.banks, rest, nodes, d, tail]
        rfl
      have allFit : (NativeOrdered.banks head rest).Bounded w := init ▸ fit
      have headFit : head.Bounded w := bounded_left allFit
      obtain ⟨arith, space, tags, room'⟩ := room
      obtain ⟨y, run, old, term, order, layout, selected, widths, rows, departures, child⟩ :=
        interior S c step nextStep later N M mem ready grid arith space tags headFit
      have nextFit : (⟨rest, y.mem⟩ : Data (registers i t js)).Bounded w := by
        refine ⟨fun k => ?_, (run.bounded headFit).2⟩
        change Fits w (rest k)
        rw [← Fin.append_right head.regs rest k]
        exact allFit.1 (Fin.natAdd (Interior i) k)
      obtain ⟨z, tailRun, ws, rs, kept, history, routes⟩ := ih d nextStep later
        (step.outputNumbering.network term.network) M y.mem child room' nextFit
      obtain ⟨last, combined, data⟩ := NativeOrdered.followedBy_exec
        (regs := rest) run tailRun
      have lim := tapes_before_advance S c n j next tail
      let front := arena n j (shrinkBits next tail) (2 ^ next) c.base
      change front.routes + front.count ≤ d.base at lim
      have lower := base_before_routes n j (shrinkBits next tail) (2 ^ next) c.base
      change c.base ≤ front.routes at lower
      have graph : GraphInput c step N mem :=
        ⟨ready.allocated, ready.holds, ready.widthEnd, ready.widthAt⟩
      have preserve (addr) (h : addr < c.base) :=
        (congrFun data addr).trans ((kept addr (by omega)).trans (old addr h))
      refine ⟨last, init.symm ▸ combined, fun e => (congrFun data _).trans (ws e),
        fun e => (congrFun data _).trans (rs e), preserve, ?_, ?_⟩
      · have frame (addr) (h : addr < front.routes + front.count) :=
          (congrFun data addr).trans (kept addr (h.trans_le lim))
        refine ⟨term, order, layout, selected.of_frame preserve, widths, graph.of_frame preserve,
          rows.of_tape_frame frame, ?_, data.symm ▸ history⟩
        · have original : ChildTapes step front
              (step.outputNumbering.network term.network).width y.mem :=
            ⟨child.widthAt, child.routing.read, departure_before_widths .., departures⟩
          exact original.of_frame rfl le_rfl frame
      · exact ⟨ready.routing.of_frame preserve, data.symm ▸ routes⟩

/-- One program per public nonempty degree schedule executes the entire selected shrinking
history. It produces the actual terminal widths and routes and preserves all earlier records. -/
theorem exists_program : ∃ (i t : Params) (program : (port j : ℕ) →
    (js : List ℕ) → Code .exact (registers i t js)),
    ∀ {K : Type} [Field K] (S : ShrinkGrid K) (w port suffix shapes : ℕ) (js : List ℕ)
      {n j : ℕ} {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
      {Z : Level (beforeRefresh js (n * 2 ^ tagBits (2 ^ j))) (2 ^ port) (port + suffix)}
      (c : Cursor) (step : ShrinkVertexStep A B) (after : ShrinkVertexHistory port suffix js B Z)
      (N : A.Network K) (M : Z.Network K) (mem : ℕ → ℕ),
      let x : Data (registers i t js) := ⟨arguments S i t port suffix shapes js n j c, mem⟩
      let a := finalArena S port suffix js n j c
      Ready S c shapes step after N M mem → GridBounds S w → Room S w port suffix js n j c →
      x.Bounded w → ∃ z, ExecWithin w (program port j js) x z (time i t port suffix js n j) ∧
        (∀ e, z.mem (a.widths + (arcNumber _ _ _ e).val) = M.width e) ∧
        (∀ e, z.mem (a.routes + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ (Z.route e)).val) ∧
        (∀ addr < c.base, z.mem addr = mem addr) ∧ Retained S (.cons step after) N M c z.mem ∧
        RoutesRetained S (.cons step after) c z.mem := by
  obtain ⟨i, inside, interior⟩ := exists_interior
  obtain ⟨t, finish, terminal⟩ := exists_terminal
  refine ⟨i, t, fun port j js => code inside finish port js j, ?_⟩
  intro K inst S w port suffix shapes js n j A B Z c step after N M mem x a ready grid room fit
  exact execute interior terminal S w port suffix shapes grid js c step after N M mem ready room fit

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
