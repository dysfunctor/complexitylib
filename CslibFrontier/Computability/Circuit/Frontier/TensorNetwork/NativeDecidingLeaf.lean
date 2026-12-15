/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryShrinkDecisionTree
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingTerminal
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeCheckedTape
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeShrinkingBlock

/-!
# Native execution of the final level of a weighted decision tree

The final admissible prefix leaves a uniquely decodable empty suffix. The program returns
the verdict of the complete tape and constructs the terminal graph named by that tape.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeBlock

namespace Terminal

private theorem retained_nil {K : Type} [Field K] {S : ShrinkGrid K} {port suffix n : ℕ}
    {A : Level n (2 ^ port) (port + suffix)} {N : A.Network K} {I : Type}
    {F : I → Level n (2 ^ port) (port + suffix)} {M : (i : I) → (F i).Network K}
    {paths : (i : I) → ShrinkVertexHistory port suffix [] A (F i)} {codec : PayloadCodec 0 I}
    (tree : ShrinkDecisionTree S port suffix [] A N I F M paths codec) (c : Cursor)
    (mem : ℕ → ℕ) (i : I) : Retained S (paths i) N (M i) c mem := by
  cases tree with
  | nil => rfl

/-- Execute an entire single-level history, including the empty suffix of each child. -/
theorem decide_leaf {k l h C H : ℕ} {p : ℕ → ℕ → Code .exact (Size k l h)}
    (machine : Pass k l h C H p) {K I : Type} [Field K] (S : ShrinkGrid K) (c : Cursor)
    {port suffix n j shapes w : ℕ} {A : Level n (2 ^ j) (shrinkBits j (port + suffix))}
    {B₀ : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ port) (port + suffix)}
    (source : ShrinkVertexStep A B₀) (N : A.Network K)
    {F : I → Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ port) (port + suffix)}
    {M : (i : I) → (F i).Network K} {paths : (i : I) → ShrinkVertexHistory port suffix [j] A (F i)}
    {codec : PayloadCodec (guessRows port suffix [j] n) I}
    (decision : ShrinkDecisionTree S port suffix [j] A N I F M paths codec)
    (mem : ℕ → ℕ) (input : Inputs S c source N shapes mem) (grid : GridBounds S w) :
    let r := port + suffix
    let out := 2 ^ port
    let a := arena n j r out c.base
    let whole := codec.read (NativeCheckedTape.words (guessRows port suffix [j] n) c.guesses mem)
    Room S w port suffix [] n j c → (state k l h S c n j r out shapes mem).Bounded w →
    ∃ z, ExecWithin w (p j out) (state k l h S c n j r out shapes mem) z
        (cost C H n j r out whole.isSome) ∧
      z.regs ((result k).castAdd (Bank l h + Bank l h)) = whole.isSome.toNat ∧
      (∀ b < c.base, z.mem b = mem b) ∧ ∀ i, whole = some i →
        (∀ e, z.mem (a.widths + (arcNumber _ _ _ e).val) = (M i).width e) ∧
        (∀ e, z.mem (a.routes + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ ((F i).route e)).val) ∧
        Retained S (paths i) N (M i) c z.mem := by
  classical
  cases decision with
  | @cons _ _ _ _ _ I B net place idx _ canonical demands terms _ J F M paths codecs branches =>
    intro r out a whole room small
    have witness (i : I) : ∃ child : NativeDecidingSlots.Child N place idx i,
        net i = (place i).outputNumbering.network child.term.network := by
      obtain ⟨term, same, ord, lay, gridTerm, rows⟩ := terms i
      exact ⟨⟨term, gridTerm, ord, lay, rows⟩, same⟩
    let ch := fun i => (witness i).choose
    have same (i : I) : net i = (place i).outputNumbering.network (ch i).term.network :=
      (witness i).choose_spec
    let head := (PayloadCodec.ofIndex idx).read (NativeCheckedTape.words a.motifs c.guesses mem)
    let t := NativeCheckedTape.words 0 (c.guesses + a.motifs * 8) mem
    have parse : whole = head.bind fun i => ((codecs i).read t).map (Sigma.mk i) :=
      NativeCheckedTape.read_append _ _ _ _ _ (fun _ _ _ => rfl)
    have bits : whole.isSome = head.isSome := by
      rw [parse]
      cases h : head with
      | none => rfl
      | some i => simpa only [Option.bind_some, Option.isSome_map, Option.isSome_some] using
          ((branches i).empty_output t).1
    obtain ⟨z, run, bit, ready, frame⟩ := machine S c canonical N place idx ch mem demands
      {input with holds := holds_other canonical input.holds} grid room.1 (Nat.two_pow_pos _)
      room.2 (bounded_left small)
    refine ⟨z, bits.symm ▸ run, bits.symm ▸ bit, frame, ?_⟩
    rintro ⟨i, v⟩ hit
    have first : head = some i := by
      rw [parse] at hit
      cases hi : head with
      | none => rw [hi] at hit; cases hit
      | some k =>
        rw [hi, Option.bind_some] at hit
        cases hk : (codecs k).read t with
        | none => rw [hk] at hit; cases hit
        | some u => rw [hk] at hit; exact congrArg (fun o => o.map Sigma.fst) hit
    have exactRows := (PayloadCodec.ofIndex_read_eq_some idx _ i).mp first
    have stored : StoredGrid S (place i) N (ch i).term c mem :=
      ⟨input.guessesEnd, (ch i).grid, fun row e => ((ch i).physical row).2.2 e |>.trans
        (congrFun (exactRows row) (NativeAdmission.supplyOrder.symm e))⟩
    have data := ready i first
    obtain ⟨widths, routes⟩ := ((branches i).empty_output t).2 v
    have tail := retained_nil (branches i) (advance S c n j port (port + suffix)) z.mem v
    rw [same i] at widths tail
    have graph : GraphInput c (place i) N mem :=
      ⟨input.allocated, holds_other _ input.holds, input.widthEnd, input.widthAt⟩
    refine ⟨fun e => (data.widths e).trans (widths e).symm, ?_, (ch i).term, (ch i).ordered,
      (ch i).selected, stored.of_frame frame,
      NativeGraphAdmission.selected_supply_le _ N _ (ch i).grid input.bounded,
      graph.of_frame frame, data.rows,
      ⟨data.widths, data.routes, departure_before_widths .., data.departures⟩, tail⟩
    intro e
    exact (data.routes e).trans (congrArg (fun a => (arcNumber _ _ _ a).val) (routes e).symm)

end Terminal

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeDecidingGraph
