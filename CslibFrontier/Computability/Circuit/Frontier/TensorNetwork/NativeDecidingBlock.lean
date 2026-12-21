/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingSchedule
import all CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeOrderedAssembly

/-!
# Deciding a complete nonempty shrinking block

One instruction tree per public degree list decides every tape. Accepted tapes produce the
terminal graph and all retained physical rows of the decoded weighted history.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock

/-- Each level has a canonical source placement for the next graph pass. -/
theorem source_exists {n j r out : ℕ} (A : Level n (2 ^ j) (shrinkBits j r)) :
    ∃ F : Level (n * 2 ^ tagBits (2 ^ j)) out r, Nonempty (ShrinkVertexStep A F) := by
  obtain ⟨_, _, layouts⟩ := A.canonical_shrink supplyOrder
  obtain ⟨F, route⟩ := layouts false out
  exact ⟨F, ⟨⟨A.shrinkGeometry, rfl, false, route⟩⟩⟩

/-- Physical verdict, terminal graph, and all retained cuts for a weighted decision tree. -/
def Decides (i t : Params) (program : (port j : ℕ) → (js : List ℕ) → Code .exact (size i t js))
    (js : List ℕ) : Prop :=
  ∀ {K I : Type} [Field K] (S : ShrinkGrid K) (w port suffix shapes : ℕ) {n j : ℕ}
    {A : Level n (2 ^ j) (shrinkBits j (laneBits port suffix js))}
    {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ js.headD port) (laneBits port suffix js)}
    (c : Cursor) (source : ShrinkVertexStep A B₀) (N : A.Network K)
    {F : I → Level (beforeRefresh (j :: js) n) (2 ^ port) (port + suffix)}
    {M : (v : I) → (F v).Network K}
    {paths : (v : I) → ShrinkVertexHistory port suffix (j :: js) A (F v)}
    {codec : PayloadCodec (guessRows port suffix (j :: js) n) I}
    (_ : ShrinkDecisionTree S port suffix (j :: js) A N I F M paths codec)
    (mem : ℕ → ℕ),
    let x : Data (size i t js) := ⟨args S i t port suffix shapes js n j c, mem⟩
    let a := finalArena S port suffix js n j c
    let decoded := codec.read (NativeCheckedTape.words (guessRows port suffix (j :: js) n)
      c.guesses mem)
    Inputs S c source N shapes mem → GridBounds S w → Room S w port suffix js n j c →
    c.guesses + guessRows port suffix (j :: js) n * 8 ≤ c.base → x.Bounded w →
    ∃ z, ExecWithin w (program port j js) x z (ticks i t port suffix js n j) ∧
      z.regs (flag i t js) = decoded.isSome.toNat ∧ (∀ b < c.base, z.mem b = mem b) ∧
      ∀ v, decoded = some v →
        (∀ e, z.mem (a.widths + (arcNumber _ _ _ e).val) = (M v).width e) ∧
        (∀ e, z.mem (a.routes + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ ((F v).route e)).val) ∧
        Retained S (paths v) N (M v) c z.mem

-- The bank type is indexed by the remaining public degrees.
private theorem execute {i t : Params} {inside : ℕ → ℕ → Code .exact (interiorSize i)}
    {finish : ℕ → ℕ → Code .exact (terminalSize t)}
    (interior : Interior.Pass i.k i.left i.right i.admission i.ranking inside)
    (terminal : Terminal.Pass t.k t.left t.right t.admission t.ranking finish) (js : List ℕ) :
    Decides i t (fun port j js => code inside finish port js j) js := by
  induction js with
  | nil =>
    intro K I inst S w port suffix shapes n j A B₀ c source N F M paths codec tree mem x a
      decoded input grid room _ fit
    have init : Terminal.state t.k t.left t.right S c n j (port + suffix) (2 ^ port)
        shapes mem = x := terminal_state ..
    obtain ⟨z, run, bit, frame, image⟩ := Terminal.decide_leaf terminal S c source N tree mem
      input grid room (init.symm ▸ fit)
    exact ⟨z, init ▸ run.mono (terminal_cost_le ..), bit, frame, image⟩
  | cons next js ih =>
    intro K I inst S w port suffix shapes n j A B₀ c source N F M paths codec tree
    cases tree with
    | @cons _ _ _ _ _ I B net place idx _ canonical demands terms J F M paths codecs br =>
      intro mem x a decoded input grid room tapeEnd fit
      let tail := laneBits port suffix js
      let nodes := n * 2 ^ tagBits (2 ^ j)
      let d := advance S c n j next tail
      let head := Interior.state i.k i.left i.right S c n j next tail shapes mem
      let rest := args S i t port suffix shapes js nodes next d
      have init : x = NativeOrdered.banks head rest := by
        dsimp only [head]
        rw [interior_state S i c n j next tail shapes mem]
        dsimp only [x, args, NativeOrdered.banks, rest, nodes, d, tail]
        rfl
      have allFit : (NativeOrdered.banks head rest).Bounded w := init ▸ fit
      have headFit : head.Bounded w := bounded_left allFit
      have witness (k : I) : ∃ ch : NativeDecidingSlots.Child N place idx k,
          net k = (place k).outputNumbering.network ch.term.network := by
        obtain ⟨term, same, ord, lay, gridTerm, rows⟩ := terms k
        exact ⟨⟨term, gridTerm, ord, lay, rows⟩, same⟩
      let ch := fun k => (witness k).choose
      have same (k : I) : net k = (place k).outputNumbering.network (ch k).term.network :=
        (witness k).choose_spec
      choose D step using fun k => source_exists (out := 2 ^ js.headD port) (B k)
      let chosen := fun k => (step k).some
      let P (v : Sigma J) (m : ℕ → ℕ) :=
        (∀ e, m (a.widths + (arcNumber _ _ _ e).val) = (M v.1 v.2).width e) ∧
        (∀ e, m (a.routes + (arcNumber _ _ _ e).val) =
          (arcNumber _ _ _ ((F v.1 v.2).route e)).val) ∧
        Retained S (paths v.1 v.2) (net v.1) (M v.1 v.2) d m
      obtain ⟨arith, space, tag, room'⟩ := room
      have lim := tapes_before_advance S c n j next tail
      let front := arena n j (shrinkBits next tail) (2 ^ next) c.base
      change front.routes + front.count ≤ d.base at lim
      have low := base_before_routes n j (shrinkBits next tail) (2 ^ next) c.base
      change c.base ≤ front.routes at low
      have tailEnd : d.guesses + guessRows port suffix (next :: js) nodes * 8 ≤ d.base := by
        change c.guesses + front.motifs * 8 + _ ≤ _
        change c.guesses + (front.motifs + guessRows port suffix (next :: js) nodes) * 8 ≤
          c.base at tapeEnd
        omega
      obtain ⟨z, run, bit, frame, success⟩ := Interior.with_suffix interior
        (q := code inside finish port js next) (zero i t js) (flag i t js) rest
        (args_zero ..) S c canonical N place chosen idx ch codecs mem demands
        {input with holds := holds_other canonical input.holds} grid P arith space tag headFit
        (fun k e => by
          change ((place k).outputNumbering.network (ch k).term.network).width e ≤ d.widthBound
          exact (place k).selected_output_le N _ (ch k).grid input.bounded e)
        (Nat.le_add_right ..) tapeEnd (by
          intro k m graph bounded
          have childInput : Inputs S d (chosen k) (net k) shapes m := (same k).symm ▸ graph
          exact ih S w port suffix shapes d (chosen k) (net k) (br k) m childInput grid room'
            tailEnd (bounded_right allFit bounded))
      refine ⟨z, ?_, bit, frame, ?_⟩
      · rw [init]
        apply run.mono
        change _ ≤ Interior.cost i.admission i.ranking n j next tail true +
          ticks i t port suffix js nodes next + 3
        apply le_trans (Nat.add_le_add_right (interior_cost_le ..) _)
        dsimp only [tail, nodes, List.headD]
        split <;> omega
      · rintro ⟨k, v⟩ yes
        obtain ⟨rows, childTapes, ws, rs, retained⟩ := success ⟨k, v⟩ yes
        have allRows := (((PayloadCodec.ofIndex idx).append codecs).correct ⟨k, v⟩ _).mp yes
        have exactRows (row : Fin (bundleCount n j (laneBits port suffix (next :: js)) *
            (3 * quarter (2 ^ j)))) : (idx.rows k row).val =
            NativeCheckedTape.words front.motifs c.guesses mem row := by
          have h := congrFun allRows (Fin.castAdd _ row)
          change Fin.append _ _ (Fin.castAdd _ row) = _ at h
          rw [Fin.append_left] at h
          exact h
        have stored : StoredGrid S (place k) N (ch k).term c mem :=
          ⟨input.guessesEnd, (ch k).grid, fun row e => ((ch k).physical row).2 e |>.trans
            (congrFun (exactRows row) (supplyOrder.symm e))⟩
        have graph : GraphInput c (place k) N mem :=
          ⟨input.allocated, holds_other _ input.holds, input.widthEnd, input.widthAt⟩
        exact ⟨ws, rs, (ch k).term, (ch k).ordered, (ch k).selected, stored.of_frame frame,
          ShrinkVertexStep.selected_supply_le _ N _ (ch k).grid input.bounded,
          graph.of_frame frame, rows, childTapes, same k ▸ retained⟩

/-- One native instruction tree for each public schedule decides that entire weighted family. -/
theorem exists_program : ∃ (i t : Params)
    (program : (port j : ℕ) → (js : List ℕ) → Code .exact (size i t js)),
    ∀ js, Decides i t program js := by
  obtain ⟨k, C, p, head⟩ := NativeDecidingGraph.exists_builder
  obtain ⟨l, h, H, inside, interior⟩ := Interior.exists_builder head
  obtain ⟨l', h', H', finish, terminal⟩ := Terminal.exists_builder head
  let i : Params := ⟨k, l, h, C, H⟩
  let t : Params := ⟨k, l', h', C, H'⟩
  refine ⟨i, t, fun port j js => code (i := i) (t := t) inside finish port js j, ?_⟩
  exact execute (i := i) (t := t) interior terminal

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph.Block
